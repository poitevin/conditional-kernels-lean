import NakanoLattices.MeasureAlgebras.BooleanDominatedConvergence

/-! Pointwise Borel convergence transported by the original evaluation. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {Z C : Type*} [MeasurableSpace Z] [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (β : SigmaBooleanEvaluation Z C cSup)

/-- The strict error cuts of evaluated coordinates are the Boolean values of
the corresponding pointwise strict error sets. -/
theorem booleanStrictErrorCut_coordinate (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (t : ℝ) :
    booleanStrictErrorCut cSup hcSup (coordinateScalar β hcSup f hf).toRational
      (coordinateScalar β hcSup g hg).toRational t =
      β.value {z | t < |f z - g z|} (measurableSet_lt measurable_const (hf.sub hg).abs) := by
  let H : Fin 2 → Z → ℝ := ![f, g]
  have hH (i : Fin 2) : Measurable (H i) := by fin_cases i <;> assumption
  have htuple : (fun i => (coordinateScalar β hcSup (H i) (hH i)).toRational) =
      ![(coordinateScalar β hcSup f hf).toRational, (coordinateScalar β hcSup g hg).toRational] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanStrictErrorCut, ← htuple, intrinsicJointBorel_of_coordinate cSup hcSup β H hH]
  rfl

/-- Pointwise convergence on a Boolean-full set implies the original
Boolean almost-everywhere convergence criterion. Only the preimages
of the countable tail events are used. -/
theorem booleanAEConverges_coordinate_of_tendstoOn (f : ℕ → Z → ℝ) (g : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    {D : Set Z} (hD : MeasurableSet D) (hfull : β.value D hD = ⊤)
    (hlim : ∀ z ∈ D, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    BooleanAEConverges cSup hcSup
      (fun n => (coordinateScalar β hcSup (f n) (hf n)).toRational)
      (coordinateScalar β hcSup g hg).toRational := by
  rw [booleanAEConverges_iff_strictCuts]
  intro k
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  let A (n : ℕ) : Set Z := {z | ε < |f n z - g z|}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const ((hf n).sub hg).abs
  let T (N : ℕ) := ⋃ n, A (N + n)
  have hT (N : ℕ) : MeasurableSet (T N) := MeasurableSet.iUnion fun n => hA (N + n)
  have htail (N : ℕ) : cSup (fun n => β.value (A (N + n)) (hA (N + n))) =
      β.value (T N) (hT N) := (β.map_iUnion _ _).symm
  have hevent : booleanCountableInf cSup (fun N => β.value (T N) (hT N)) =
      β.value (⋂ N, T N) (MeasurableSet.iInter hT) := by
    unfold booleanCountableInf
    simp_rw [← β.map_compl, ← β.map_iUnion, ← β.map_compl, compl_iUnion, compl_compl]
  simp_rw [booleanStrictErrorCut_coordinate cSup hcSup β]
  change booleanCountableInf cSup (fun N => cSup (fun n => β.value (A (N + n)) (hA (N + n)))) = ⊥
  simp_rw [htail, hevent]
  apply bot_unique
  have hsmall : (⋂ N, T N) ⊆ Dᶜ := by
    intro z hz hzD
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim z hzD) ε (by dsimp [ε]; positivity)
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hz N)
    have hclose := hN (N + n) (Nat.le_add_right N n)
    rw [Real.dist_eq] at hclose
    exact (not_lt_of_ge hclose.le) hn
  have hbot : β.value Dᶜ hD.compl = ⊥ := by rw [β.map_compl D hD, hfull, compl_top]
  rw [← hbot]
  exact coordinateValue_mono cSup hcSup β (MeasurableSet.iInter hT) hD.compl hsmall

/-- A pointwise null sequence of nonnegative Borel functions with an integrable
majorant has positive cut integrals tending to zero on the original algebra. -/
theorem booleanPositiveIntegral_tendsto_zero_of_nonnegative_coordinate
    {Z C : Type*} [MeasurableSpace Z] [BooleanAlgebra C]
    (join : (ℕ → C) → C) (joins : ∀ a, IsLUB (range a) (join a))
    (β : SigmaBooleanEvaluation Z C join) (ν : BooleanSigmaMeasureData C join)
    (f : ℕ → Z → ℝ) (hf : ∀ n, Measurable (f n)) (b : Z → ℝ) (hb : Measurable b)
    (hnonneg : ∀ n z, 0 ≤ f n z) (hdom : ∀ n z, f n z ≤ b z)
    (hfin : booleanPositiveIntegral join joins ν (coordinateScalar β joins b hb).toRational < ∞)
    (hlim : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 0)) :
    Tendsto (fun n => booleanPositiveIntegral join joins ν (coordinateScalar β joins (f n) (hf n)).toRational)
      atTop (𝓝 0) := by
  let sf n := (coordinateScalar β joins (f n) (hf n)).toRational
  let sb := (coordinateScalar β joins b hb).toRational
  let zero := booleanScalarConst join joins 0
  have hz : (coordinateScalar β joins (fun _ => (0 : ℝ)) measurable_const).toRational = zero :=
    (booleanScalarConst_coordinate join joins β 0).symm
  have hconv : BooleanAEConverges join joins sf zero := by
    rw [← hz]
    exact booleanAEConverges_coordinate_of_tendstoOn join joins β f _ hf measurable_const
      MeasurableSet.univ β.map_univ (fun z _ => hlim z)
  have hb0 : zero ≤ sb := by
    rw [← hz]
    exact coordinateScalar_le_of_le join joins β _ _ measurable_const hb
      (fun z => (hnonneg 0 z).trans (hdom 0 z))
  have habs (n : ℕ) : booleanScalarAbs join joins (sf n) = sf n := by
    rw [show sf n = (coordinateScalar β joins (f n) (hf n)).toRational from rfl,
      booleanScalarAbs_coordinate join joins β]
    congr 1
    exact funext fun z => abs_of_nonneg (hnonneg n z)
  have hs (n : ℕ) : booleanScalarAbs join joins (sf n) ≤ sb := by
    rw [habs n]
    exact coordinateScalar_le_of_le join joins β _ _ (hf n) hb (hdom n)
  have hsub (n : ℕ) : booleanScalarSub join joins (sf n) zero = sf n := by
    rw [show sf n = (coordinateScalar β joins (f n) (hf n)).toRational from rfl,
      ← hz, booleanScalarSub_coordinate join joins β]
    congr 1
    exact funext fun z => sub_zero (f n z)
  obtain ⟨_, _, _, herr, _⟩ := booleanDominatedConvergence join joins ν sf zero sb hconv hb0 hfin hs
  simpa only [hsub, habs] using herr

end

end NakanoLattices

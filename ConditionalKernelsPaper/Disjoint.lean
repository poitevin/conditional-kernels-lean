import NakanoLattices.ParameterBands.Support
import NakanoLattices.Conditioning.ConditionalScaleSupport
import NakanoLattices.Conditioning.ConditionalExponentHalving
import NakanoLattices.ParameterBands.DisjointSumParameterAlgebras

/-! Example 4.6 on an arbitrary disjoint family in the original algebra. -/

namespace NakanoLattices.BooleanNakanoSpace
open Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

variable {C ι : Type*} [CompleteBooleanAlgebra C]
local notation "joins" => fun a : ℕ → _ => ⨆ n, a n
local notation "lub" => fun _ => isLUB_iSup
variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}
  {e : ι → C} (hd : Pairwise fun i j => Disjoint (e i) (e j))
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => booleanScalarSupport joins lub
local instance paperDisjointIdeal (a : C) : CompleteBooleanAlgebra (Iic a) := principalIdealCompleteBooleanAlgebra a

include hd

theorem disjoint_mass_sum_le (m : BooleanSigmaMeasureData C joins) {b : C}
    (hle : ∀ i, e i ≤ b) : ∑' i, m.mass (e i) ≤ m.mass b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← booleanMeasureMass_finset_sup joins lub m e hd s]
  exact booleanMeasureMass_mono joins lub m (Finset.sup_le fun i _ => hle i)

/-- The finite weight of a single vector bounds every disjoint sum of its pieces. -/
theorem disjoint_projection_sum (x : X) :
    (∑' i, cutModular (eventProjection (e i) x)) ≤ cutModular x := by
  let r : ι → Iic (σ x.scalar) := fun i => ⟨e i ⊓ σ x.scalar, inf_le_right⟩
  have hr : Pairwise fun i j => Disjoint (r i) (r j) := by
    intro i j hij
    apply disjoint_iff.mpr
    apply Subtype.ext
    exact disjoint_iff.mp ((hd hij).mono (inf_le_left : e i ⊓ σ x.scalar ≤ e i)
      (inf_le_left : e j ⊓ σ x.scalar ≤ e j))
  have he (i : ι) : cutModular (eventProjection (e i) x) =
      (conditionalScaleSupportMeasure x).mass (r i) := by
    have h : eventProjection (r i).1 x = eventProjection (e i) x := by
      change eventProjection (e i ⊓ σ x.scalar) x = _
      rw [← eventProjection_comp_eventProjection, (eventProjection_eq_self_iff _ x).mpr le_rfl]
    exact (congrArg cutModular h.symm).trans (modular_eventProjection x (r i).1)
  simp_rw [he]
  exact (disjoint_mass_sum_le hr (conditionalScaleSupportMeasure x) (fun _ => le_top)).trans_eq
    (weightOn_mass_support x)

theorem countable_nonzero_projections (x : X) :
    {i | eventProjection (e i) x ≠ 0}.Countable := by
  have h := Summable.countable_support_ennreal
    ((disjoint_projection_sum hd x).trans_lt x.finite_modular).ne
  apply h.mono
  intro i hi hm
  apply hi
  apply ext
  exact (booleanNakanoModular_eq_zero_iff joins lub μ p.scalar p.one_le_lower p.full _).mp hm

theorem no_common_support [Uncountable ι] (hne : ∀ i, e i ≠ ⊥) (x : X) :
    ¬ (⨆ i, e i) ≤ σ x.scalar := by
  intro h
  apply (not_countable_univ : ¬ (Set.univ : Set ι).Countable)
  apply (countable_nonzero_projections hd x).mono
  intro i _ hz
  apply hne i
  exact (inf_eq_left.mpr ((le_iSup e i).trans h)).symm.trans (eventProjection_eq_zero_iff.mp hz)

/-- Even a different strictly positive mass cannot give a countable cover
by finite events on this band. Only the join of the family needs covering. -/
theorem no_sigmaFinite_on_band [Uncountable ι] (hne : ∀ i, e i ≠ ⊥)
    (m : BooleanSigmaMeasureData C joins) (b : ℕ → C)
    (hf : ∀ n, m.mass (b n) < ⊤) : ¬ (⨆ i, e i) ≤ ⨆ n, b n := by
  intro h
  have hc (n : ℕ) : {i | e i ⊓ b n ≠ ⊥}.Countable := by
    have hd' : Pairwise fun i j => Disjoint (e i ⊓ b n) (e j ⊓ b n) :=
      fun _ _ hij => (hd hij).mono inf_le_left inf_le_left
    have hs := disjoint_mass_sum_le (e := fun i => e i ⊓ b n) hd' m
      (b := b n) (fun _ => inf_le_right)
    exact (Summable.countable_support_ennreal (hs.trans_lt (hf n)).ne).mono
      fun _ hi ht => hi ((m.mass_eq_zero_iff _).mp ht)
  apply (not_countable_univ : ¬ (Set.univ : Set ι).Countable)
  refine (countable_iUnion hc).mono fun i _ => mem_iUnion.mpr ?_
  by_contra! hh
  apply hne i
  rw [← inf_eq_left.mpr ((le_iSup e i).trans h), inf_iSup_eq]
  exact iSup_eq_bot.mpr fun n => by simpa using hh n

end
end NakanoLattices.BooleanNakanoSpace

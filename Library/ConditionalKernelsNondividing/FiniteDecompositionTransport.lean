import ConditionalKernelsNondividing.FiniteComponentExtension
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates

/-! Exact transport of finite positive disjoint decompositions of one
anchor into an atomless saturated equal-law target. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open BanachLatticeFormula
open scoped ENNReal BigOperators

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {r : BallRadius} {κ : Cardinal.{v}}

local instance finiteDecompositionSourceRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- A positive component and its remainder can both be matched by
weighted exponent law, with the target anchor fixed. -/
theorem exists_positiveComponent_matching_exponentLaws_of_isSaturated
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ClosedBall (p.Space μ) r) (b : ClosedBall (q.Space ν) r)
    (hb : 0 ≤ b.1)
    (hlaw : (p.modularMeasure μ a.1 : Measure Ω).map p =
      (q.modularMeasure ν b.1 : Measure Y).map q)
    (c : p.Space μ) (hc : IsPositiveComponentOf c a.1) :
    ∃ d : q.Space ν, IsPositiveComponentOf d b.1 ∧
      (p.modularMeasure μ c : Measure Ω).map p =
        (q.modularMeasure ν d : Measure Y).map q ∧
      (p.modularMeasure μ (a.1 - c) : Measure Ω).map p =
        (q.modularMeasure ν (b.1 - d) : Measure Y).map q := by
  let s : Set Ω := {ω | 0 < c.1 ω}
  have hs : MeasurableSet s := measurableSet_lt measurable_const c.1.measurable
  have heq : Exponent.Space.indicatorPart p a.1 s hs = c :=
    indicatorPart_posSupport_eq_of_component hc.2.1 hc.2.2.1 hc.2.2.2
  obtain ⟨t, ht, hpart, _⟩ := exists_indicatorPart_matching_exponentLaw_of_isSaturated
    hp hq hν hsat hκ a b hc.1 hb hlaw hs
  have hcompl := indicatorPart_compl_exponentLaw_eq_of_exponentLaw_eq
    a.1 b.1 hlaw hs ht hpart
  have hsource : a.1 - c = Exponent.Space.indicatorPart p a.1 sᶜ hs.compl := by
    have h := Exponent.Space.indicatorPart_add_compl p a.1 s hs
    rw [heq] at h
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  have htarget : b.1 - Exponent.Space.indicatorPart q b.1 t ht =
      Exponent.Space.indicatorPart q b.1 tᶜ ht.compl := by
    exact sub_eq_iff_eq_add.mpr (by
      simpa only [add_comm] using (Exponent.Space.indicatorPart_add_compl q b.1 t ht).symm)
  refine ⟨Exponent.Space.indicatorPart q b.1 t ht,
    isPositiveComponentOf_indicatorPart b.1 hb ht, ?_, ?_⟩
  · simpa only [heq] using hpart
  · simpa only [hsource, htarget] using hcompl

/-- The first coordinate of a positive disjoint tuple is a positive
component of its sum. -/
theorem head_isPositiveComponentOf_sum {m : ℕ} (f : Fin (m + 1) → p.Space μ)
    (hf : ∀ i, 0 ≤ f i) (hpair : Pairwise fun i j => |f i| ⊓ |f j| = 0) :
    IsPositiveComponentOf (f 0) (∑ i, f i) := by
  have htailpos : ∀ i : Fin m, 0 ≤ f i.succ := fun i => hf i.succ
  have htaildisj : Pairwise fun i j : Fin m => LatticeDisjoint (f i.succ) (f j.succ) := by
    intro i j hij
    exact hpair (fun h => hij (Fin.succ_inj.mp h))
  have htail : (∑ i, f i) - f 0 = ∑ i : Fin m, f i.succ := by
    rw [Fin.sum_univ_succ, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg (fun i _ => hf i), hf 0,
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ 0), ?_⟩
  rw [htail]
  have hd := LatticeDisjoint.sum_right_of_pairwise (f 0) (fun i : Fin m => f i.succ)
    htaildisj (fun i => hpair (Fin.succ_ne_zero i).symm) Finset.univ
  simpa only [LatticeDisjoint, abs_of_nonneg (hf 0),
    abs_of_nonneg (Finset.sum_nonneg fun i _ => htailpos i)] using hd

/-- Transport every piece of a finite positive disjoint decomposition,
preserving its full exponent law and the sum exactly. This iterates
one-anchor matching on complements; the saturation cardinal only has
to exceed one, regardless of the number of pieces. -/
theorem exists_finiteDisjointDecomposition_matching_exponentLaws_of_isSaturated
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ) (m : ℕ)
    (a : ClosedBall (p.Space μ) r) (b : ClosedBall (q.Space ν) r)
    (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hlaw : (p.modularMeasure μ a.1 : Measure Ω).map p =
      (q.modularMeasure ν b.1 : Measure Y).map q)
    (f : Fin m → p.Space μ) (hf : ∀ i, 0 ≤ f i)
    (hpair : Pairwise fun i j => |f i| ⊓ |f j| = 0) (hsum : ∑ i, f i = a.1) :
    ∃ g : Fin m → q.Space ν,
      (∀ i, 0 ≤ g i) ∧ (Pairwise fun i j => |g i| ⊓ |g j| = 0) ∧
      (∑ i, g i = b.1) ∧
      ∀ i, (p.modularMeasure μ (f i) : Measure Ω).map p =
        (q.modularMeasure ν (g i) : Measure Y).map q := by
  induction m generalizing a b with
  | zero =>
      have ha0 : a.1 = 0 := by
        simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hsum.symm
      have hb0 : b.1 = 0 := norm_eq_zero.mp (by
        rw [← norm_eq_of_map_modularMeasure_exponent_eq hlaw, ha0, norm_zero])
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hb0.symm,
        (fun i => Fin.elim0 i)⟩
  | succ m ih =>
      have hc : IsPositiveComponentOf (f 0) a.1 := by
        rw [← hsum]
        exact head_isPositiveComponentOf_sum f hf hpair
      obtain ⟨d, hd, hhead, hrest⟩ := exists_positiveComponent_matching_exponentLaws_of_isSaturated
        hp hq hν hsat hκ a b hb hlaw (f 0) hc
      have hac : 0 ≤ a.1 - f 0 := sub_nonneg.mpr hc.2.2.1
      have hbd : 0 ≤ b.1 - d := sub_nonneg.mpr hd.2.2.1
      have hna : ‖a.1 - f 0‖ ≤ (r : ℕ) := by
        apply le_trans (norm_le_norm_of_abs_le_abs ?_) a.2
        rw [abs_of_nonneg hac, abs_of_nonneg ha]
        exact sub_le_self _ (hf 0)
      have hnb : ‖b.1 - d‖ ≤ (r : ℕ) := by
        apply le_trans (norm_le_norm_of_abs_le_abs ?_) b.2
        rw [abs_of_nonneg hbd, abs_of_nonneg hb]
        exact sub_le_self _ hd.2.1
      have htailsum : ∑ i : Fin m, f i.succ = a.1 - f 0 := by
        rw [← hsum, Fin.sum_univ_succ, add_sub_cancel_left]
      have htailpair : Pairwise fun i j : Fin m => |f i.succ| ⊓ |f j.succ| = 0 :=
        fun _ _ hij => hpair (fun h => hij (Fin.succ_inj.mp h))
      obtain ⟨g, hg, hgpair, hgsum, hglaw⟩ := ih
        ⟨a.1 - f 0, hna⟩ ⟨b.1 - d, hnb⟩ hac hbd hrest
        (fun i => f i.succ) (fun i => hf i.succ) htailpair htailsum
      have hcross (i : Fin m) : |d| ⊓ |g i| = 0 := by
        have hle : g i ≤ b.1 - d :=
          (Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ i)).trans_eq hgsum
        rw [abs_of_nonneg hd.2.1, abs_of_nonneg (hg i)]
        apply le_antisymm
        · exact (inf_le_inf_left d hle).trans_eq hd.2.2.2
        · exact le_inf hd.2.1 (hg i)
      refine ⟨Fin.cons d g, ?_, ?_, ?_, ?_⟩
      · intro i
        exact Fin.cases hd.2.1 hg i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro hij
            exact (hij rfl).elim
          · intro _
            exact hcross j
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            exact (inf_comm _ _).trans (hcross i)
          · intro hij
            exact hgpair (fun h => hij (congrArg Fin.succ h))
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hgsum]
        abel
      · intro i
        exact Fin.cases hhead hglaw i

end
end ConditionalKernelsNondividing

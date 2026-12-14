import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyRealRestriction
import ConditionalKernelsNondividing.GlobalGeometricExtension
import ContinuousLogic.Types.DefinableAutomorphism

/-! Realization of types over small families of countable quotient parameters. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} {n : ℕ} {Ω : Context L n}
  {U : Structure.{u, v, w, x} L}
  (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
  (hδ : IsPseudometric F δ)

local notation "M" => Structure.toPrestructure U
local notation "E" => expand F δ h

include hδ in
/-- Real saturation realizes every type of a finite real tuple over a small family of parameters
in the quotient expansion. Each named quotient point uses countably many real coordinates. -/
theorem realizedType_surjective_real_of_isSaturated
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ) (hκ : Cardinal.aleph0 < κ)
    {Names : (signature F).SortType → Type z} (parameter : ∀ s, Names s → (E).Carrier s)
    (hsmall : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) < Cardinal.lift.{max u a z} κ) :
    Function.Surjective (fun b : (M).Assignment Ω =>
      realizedType E parameter (realAssignment F δ h b)) := by
  intro p
  let dummy : (M).Assignment Ω := fun j => Classical.choice ((M).carrierNonempty (Ω j))
  have hdense (s : (signature F).SortType) (p : Names s) (k : ℕ) :
      ∃ c : ValueCode F M s, dist (realizeValueCode F δ h c) (parameter s p) < predicateApproximationError k := by
    obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp (denseRange_realizeValueCode F δ h s)
      (parameter s p) (predicateApproximationError k) (predicateApproximationError_pos k)
    exact ⟨c, by rwa [dist_comm]⟩
  choose code hcode using hdense
  let Index := Fin n ⊕ ((Σ s, Names s) × ℕ × ℕ)
  let point : Index → ULift.{max u v w x} (Σ s, (M).Carrier s) := fun
    | .inl j => ULift.up ⟨Ω j, dummy j⟩
    | .inr (⟨s, p⟩, k, j) => ULift.up (codeCoordinate F (code s p k) j)
  let A (s : L.SortType) : Set (U.Carrier s) := {b | ULift.up ⟨s, b⟩ ∈ Set.range point}
  have hdummy (j : Fin n) : dummy j ∈ A (Ω j) := ⟨Sum.inl j, rfl⟩
  have hcodes (s : (signature F).SortType) (p : Names s) (η : ℝ) (hη : 0 < η) :
      ∃ c : ValueCode F M s, CodeIn F A c ∧ dist (realizeValueCode F δ h c) (parameter s p) < η := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    refine ⟨code s p k, fun j => ⟨Sum.inr (⟨s, p⟩, k, j), rfl⟩, (hcode s p k).trans ?_⟩
    exact hk
  have hκlift : Cardinal.aleph0 < Cardinal.lift.{max u a z} κ := by
    have hlift : Cardinal.lift.{max u a z} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{max u a z} κ := Cardinal.lift_lt.2 hκ
    simpa only [Cardinal.lift_aleph0] using hlift
  have hIndex : Cardinal.lift.{max u v w x} (Cardinal.mk Index) < Cardinal.lift.{max u a z} κ := by
    simp only [Index, Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_add, Cardinal.lift_mul,
      Cardinal.lift_lift, Cardinal.lift_mk_fin, Cardinal.lift_aleph0, Cardinal.lift_natCast]
    exact Cardinal.add_lt_of_lt hκlift.le ((Cardinal.natCast_lt_aleph0 (n := n)).trans hκlift)
      (Cardinal.mul_lt_of_lt hκlift.le hsmall (Cardinal.mul_lt_of_lt hκlift.le hκlift hκlift))
  let unpack : Set.range point → Σ s, LiftedSubsetNames U A s := fun b =>
    ⟨b.val.down.1, ULift.up ⟨b.val.down.2, b.2⟩⟩
  have hsurj : Function.Surjective unpack := by
    rintro ⟨s, b⟩
    exact ⟨⟨ULift.up ⟨s, b.down.1⟩, b.down.2⟩, rfl⟩
  have hliftA : Cardinal.lift.{max u a z} (Cardinal.mk (Σ s, LiftedSubsetNames U A s)) <
      Cardinal.lift.{max u a z} κ :=
    (Cardinal.lift_le.2 (Cardinal.mk_le_of_surjective hsurj)).trans_lt
      ((Cardinal.mk_range_le_lift (f := point)).trans_lt hIndex)
  have hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ := Cardinal.lift_lt.1 hliftA
  obtain ⟨q, hq⟩ := parameterRestriction_surjective parameter E (fun _ b => b) p
  let qReal := restrictRealType F δ h q
  let restrictA := parameterRestriction (domain := Ω) (liftedSubsetParameter U A) M (fun _ b => b)
  obtain ⟨b, hb⟩ := realizedType_surjective_of_isSaturated hsat (liftedSubsetParameter U A) hA (restrictA qReal)
  let qb := realizedType E (fun _ p => p) (realAssignment F δ h b)
  have hbReal : restrictRealType F δ h qb = realizedType M (fun _ p => p) b := by
    apply CompleteTypeSpace.ext
    intro ψ
    exact value_liftRealParameterizedFormula F δ h ψ (δN := δ) (hN := h) (fun _ p => p) b
  have hagree (ψ : ParameterizedFormula L (fun s => A s) Ω) :
      qReal.1 (ψ.reindexParameters (fun _ p => p.val)) =
        (restrictRealType F δ h qb).1 (ψ.reindexParameters (fun _ p => p.val)) := by
    let ψA := ψ.reindexParameters (fun r (p : A r) => (ULift.up p : LiftedSubsetNames U A r))
    have hv := congrFun (congrArg Subtype.val
      ((parameterRestriction_realizedType (liftedSubsetParameter U A) M (fun _ p => p) b).trans hb)) ψA
    change (realizedType M (fun _ p => p) b).1 (ψA.reindexParameters (liftedSubsetParameter U A)) =
      qReal.1 (ψA.reindexParameters (liftedSubsetParameter U A)) at hv
    rw [reindexParameters_reindexParameters] at hv
    rw [hbReal]
    exact hv.symm
  have hcompare := parameterRestriction_eq_of_agree_on_codes F δ h hδ parameter dummy hdummy hcodes
    (q := q) (r := qb) hagree
  refine ⟨b, ?_⟩
  exact (parameterRestriction_realizedType parameter E (fun _ p => p) (realAssignment F δ h b)).symm.trans
    (hcompare.symm.trans hq)

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily

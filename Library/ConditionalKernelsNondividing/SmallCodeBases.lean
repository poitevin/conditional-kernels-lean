import ConditionalKernelsNondividing.ParameterizedCodeTransfer

/-! Small real bases containing all coordinates of small expanded parameter families. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x y q

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- At an uncountable controlling cardinal, every small named family of full codes is
supported in one small real base. No regularity, saturation, or stability is required. -/
theorem exists_small_realCodeBase (U : Structure.{u, v, w, x} L)
    {κ : Cardinal.{max u v w x}} (hκ : Cardinal.aleph0 < κ)
    {Names : (signature F).SortType → Type q}
    (parameter : ∀ s, Names s → ValueCode F U.toPrestructure s)
    (hsmall : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
      Cardinal.lift.{max u a q} κ) :
    ∃ A : ∀ r, Set (U.Carrier r),
      Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ ∧
        ∀ s (p : Names s), CodeIn F A (parameter s p) := by
  let Index := (Σ s, Names s) × ℕ
  let point : Index → ULift.{max u v w x} (Σ r, U.Carrier r) :=
    fun p => ULift.up (codeCoordinate F (parameter p.1.1 p.1.2) p.2)
  let A (r : L.SortType) : Set (U.Carrier r) := {b | ULift.up ⟨r, b⟩ ∈ Set.range point}
  have hκlift : Cardinal.aleph0 < Cardinal.lift.{max u a q} κ := by
    have hlift : Cardinal.lift.{max u a q} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{max u a q} κ := Cardinal.lift_lt.2 hκ
    simpa only [Cardinal.lift_aleph0] using hlift
  have hIndex : Cardinal.lift.{max u v w x} (Cardinal.mk Index) < Cardinal.lift.{max u a q} κ := by
    simp only [Index, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_mul, Cardinal.lift_lift,
      Cardinal.lift_aleph0]
    exact Cardinal.mul_lt_of_lt hκlift.le hsmall hκlift
  let unpack : Set.range point → Σ r, LiftedSubsetNames U A r := fun b =>
    ⟨b.val.down.1, ULift.up ⟨b.val.down.2, b.2⟩⟩
  have hsurj : Function.Surjective unpack := by
    rintro ⟨r, b⟩
    exact ⟨⟨ULift.up ⟨r, b.down.1⟩, b.down.2⟩, rfl⟩
  have hliftA : Cardinal.lift.{max u a q} (Cardinal.mk (Σ r, LiftedSubsetNames U A r)) <
      Cardinal.lift.{max u a q} κ :=
    (Cardinal.lift_le.2 (Cardinal.mk_le_of_surjective hsurj)).trans_lt
      ((Cardinal.mk_range_le_lift (f := point)).trans_lt hIndex)
  have hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ := Cardinal.lift_lt.1 hliftA
  refine ⟨A, hA, ?_⟩
  intro s p n
  exact ⟨(⟨s, p⟩, n), rfl⟩

/-- Uncountable source saturation returns each nonempty finite mixed coded tuple from a
real elementary extension, preserving all expanded formula values over any small named
real/imaginary parameter family. The real code base and all parameter codes are derived. -/
theorem exists_codes_sameParameterizedValues_of_smallNames
    {U : Structure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ) (e : ElementaryEmbedding U.toPrestructure N)
    (δ : Distances F U.toPrestructure) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {Names : (signature F).SortType → Type q}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s)
    (hsmall : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
      Cardinal.lift.{max u a q} κ)
    {n : ℕ} (Ω : Context (signature F) (n + 1)) (objects : ∀ j, ValueCode F N (Ω j)) :
    ∃ codes : ∀ j, ValueCode F U.toPrestructure (Ω j),
      ∀ φ : ParameterizedFormula (signature F) Names Ω,
        φ.value (expand F (extendDistances F δ h e) (h.extend e))
            (fun s p => embed F δ h hδ e s (parameter s p))
            (realizeCodes F (extendDistances F δ h e) (h.extend e) objects) =
          φ.value (expand F δ h) parameter (realizeCodes F δ h codes) := by
  choose parameterCode hcode using fun s (p : Names s) =>
    realizeValueCode_surjective_of_isSaturated F hsat hκ δ h hδ s (parameter s p)
  obtain ⟨A, hA, hparameter⟩ := exists_small_realCodeBase F U hκ parameterCode hsmall
  obtain ⟨codes, hcodes⟩ := exists_codes_sameParameterizedValues_of_smallCodeBase
    F hsat hκ.le e δ h hδ parameterCode A hA hparameter Ω objects
  refine ⟨codes, ?_⟩
  intro φ
  simpa only [hcode] using hcodes φ

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily

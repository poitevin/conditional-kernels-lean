import ContinuousLogic.Morphisms

/-! Two-sided exact one-variable qf extension determines every actual
formula. The finite-base extension property and the proof use the original
typed syntax and work across distinct carrier universes. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic

universe u v w x y

/-- Every qf-equal finite pair can be extended by a single source object
while retaining the original target base literally. -/
def HasFiniteQuantifierFreeExtension {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (N : Prestructure.{u, v, w, y} L) : Prop :=
  ∀ {m : ℕ} {Γ : Context L m} (r : L.SortType) (a : M.Assignment Γ) (b : N.Assignment Γ),
    (∀ φ : Formula L Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a) →
      ∀ z : M.Carrier r, ∃ w : N.Carrier r,
        ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
          φ.realize N (Fin.cons w b) = φ.realize M (Fin.cons z a)

/-- Exact finite qf extension in both directions gives full formula
agreement, by induction on the two actual quantifiers. -/
theorem realize_eq_of_quantifierFreeExtensions
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (forth : HasFiniteQuantifierFreeExtension M N)
    (back : HasFiniteQuantifierFreeExtension N M)
    {m : ℕ} {Γ : Context L m} (φ : Formula L Γ)
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ ψ : Formula L Γ, ψ.IsQuantifierFree → ψ.realize N b = ψ.realize M a) :
    φ.realize N b = φ.realize M a := by
  induction φ with
  | distance s t => exact hbase _ (.distance s t)
  | predicate symbol args => exact hbase _ (.predicate symbol args)
  | constant value => rfl
  | connective gate children ih =>
      change gate (fun i => (children i).realize N b) = gate (fun i => (children i).realize M a)
      exact congrArg gate (funext fun i => ih i a b hbase)
  | iSup r body ih =>
      change (⨆ w : N.Carrier r, body.realize N (Fin.cons w b)) =
        ⨆ z : M.Carrier r, body.realize M (Fin.cons z a)
      apply le_antisymm
      · apply iSup_le
        intro w
        obtain ⟨z, hz⟩ := back r b a (fun ψ hψ => (hbase ψ hψ).symm) w
        rw [ih (Fin.cons z a) (Fin.cons w b) (fun ψ hψ => (hz ψ hψ).symm)]
        exact le_iSup (fun z => body.realize M (Fin.cons z a)) z
      · apply iSup_le
        intro z
        obtain ⟨w, hw⟩ := forth r a b hbase z
        rw [← ih (Fin.cons z a) (Fin.cons w b) hw]
        exact le_iSup (fun w => body.realize N (Fin.cons w b)) w
  | iInf r body ih =>
      change (⨅ w : N.Carrier r, body.realize N (Fin.cons w b)) =
        ⨅ z : M.Carrier r, body.realize M (Fin.cons z a)
      apply le_antisymm
      · apply le_iInf
        intro z
        obtain ⟨w, hw⟩ := forth r a b hbase z
        rw [← ih (Fin.cons z a) (Fin.cons w b) hw]
        exact iInf_le (fun w => body.realize N (Fin.cons w b)) w
      · apply le_iInf
        intro w
        obtain ⟨z, hz⟩ := back r b a (fun ψ hψ => (hbase ψ hψ).symm) w
        rw [ih (Fin.cons z a) (Fin.cons w b) (fun ψ hψ => (hz ψ hψ).symm)]
        exact iInf_le (fun z => body.realize M (Fin.cons z a)) z

end ConditionalKernelsNondividing

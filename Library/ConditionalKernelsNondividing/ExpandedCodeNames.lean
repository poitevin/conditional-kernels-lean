import ConditionalKernelsNondividing.FullCodeNames
import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTypes

/-! Names in the EXPANDED language for the real coordinates of decoded
objects. A decoded real object always reads coordinate zero. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CountableDefinableMetricQuotient (Tuple)

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)
  (B : (signature F).SortType → Type (max u a z))

local notation "codeCtx" => countableCodeArrayContext F Ξ enumeration
local notation "realCtx" => (fun n : ℕ => (Sum.inl (codeCtx n) : L.SortType ⊕ ι))

def expandedArrayCoordinateName (j : Fin k) (n : ℕ) :
    CountableTupleNames B (realCtx) (.inl (fullCodeContext F (Ξ j) n)) :=
  .inr ⟨enumeration.symm (j, n),
    congrArg Sum.inl (countableCodeArrayContext_symm_apply F Ξ enumeration j n)⟩

private theorem realCarrier_cast
    {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
    {s t : L.SortType} (he : s = t) (a : M.Carrier s) :
    (congrArg Sum.inl he) ▸ (show (expand F δ h).Carrier (.inl s) from a) = he ▸ a := by
  cases he
  rfl

theorem value_expandedArrayCoordinateName
    {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
    (base : ∀ s, B s → (expand F δ h).Carrier s) (tuple : Tuple codeCtx M)
    (j : Fin k) (n : ℕ) :
    countableNamedParameters (M := expand F δ h) base (Γ := realCtx)
        (fun i => show (expand F δ h).Carrier (realCtx i) from tuple i) _
        (expandedArrayCoordinateName F Ξ enumeration B j n) =
      countableCodeArrayCoordinate F Ξ enumeration tuple j n :=
  realCarrier_cast F δ h (countableCodeArrayContext_symm_apply F Ξ enumeration j n)
    (tuple (enumeration.symm (j, n)))

def effectiveCodeCoordinate : (signature F).SortType → ℕ → ℕ
  | .inl _, _ => 0
  | .inr _, n => n

theorem fullCodeContext_effectiveCodeCoordinate (s : (signature F).SortType) (n : ℕ) :
    fullCodeContext F s (effectiveCodeCoordinate F s n) = fullCodeContext F s n := by
  cases s <;> rfl

def decodedCoordinateName (j : Fin k) (n : ℕ) :
    CountableTupleNames B (realCtx) (.inl (fullCodeContext F (Ξ j) n)) :=
  (congrArg Sum.inl (fullCodeContext_effectiveCodeCoordinate F (Ξ j) n)) ▸
    expandedArrayCoordinateName F Ξ enumeration B j (effectiveCodeCoordinate F (Ξ j) n)

private theorem interpret_cast {M : Prestructure (signature F)}
    {Names : (signature F).SortType → Type*} (parameter : ∀ s, Names s → M.Carrier s)
    {s t : (signature F).SortType} (he : s = t) (name : Names s) :
    parameter t (he ▸ name) = he ▸ parameter s name := by
  cases he
  rfl

private theorem fullCodeTuple_ofFullTuple_effective
    {M : Prestructure.{u, v, w, x} L}
    (s : (signature F).SortType) (tuple : Tuple (fullCodeContext F s) M) (n : ℕ) :
    (fullCodeContext_effectiveCodeCoordinate F s n) ▸ tuple (effectiveCodeCoordinate F s n) =
      fullCodeTuple F (valueCodeOfFullTuple F s tuple) n := by
  cases s <;> rfl

theorem value_decodedCoordinateName
    {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
    (base : ∀ s, B s → (expand F δ h).Carrier s) (tuple : Tuple codeCtx M)
    (j : Fin k) (n : ℕ) :
    countableNamedParameters (M := expand F δ h) base (Γ := realCtx)
        (fun i => show (expand F δ h).Carrier (realCtx i) from tuple i) _
        (decodedCoordinateName F Ξ enumeration B j n) =
      fullCodeTuple F (decodeCountableCodeArray F Ξ enumeration tuple j) n := by
  unfold decodedCoordinateName
  refine (interpret_cast (F := F)
    (countableNamedParameters (M := expand F δ h) base (Γ := realCtx)
      (fun i => show (expand F δ h).Carrier (realCtx i) from tuple i))
    (congrArg Sum.inl (fullCodeContext_effectiveCodeCoordinate F (Ξ j) n))
    (expandedArrayCoordinateName F Ξ enumeration B j (effectiveCodeCoordinate F (Ξ j) n))).trans ?_
  have hv := value_expandedArrayCoordinateName F Ξ enumeration B δ h base tuple j
    (effectiveCodeCoordinate F (Ξ j) n)
  refine (congrArg (fun value =>
    (congrArg Sum.inl (fullCodeContext_effectiveCodeCoordinate F (Ξ j) n)) ▸ value) hv).trans ?_
  exact (realCarrier_cast F δ h (fullCodeContext_effectiveCodeCoordinate F (Ξ j) n)
    (countableCodeArrayCoordinate F Ξ enumeration tuple j (effectiveCodeCoordinate F (Ξ j) n))).trans
      (fullCodeTuple_ofFullTuple_effective F (Ξ j)
        (countableCodeArrayCoordinate F Ξ enumeration tuple j) n)

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily

import ConditionalKernelsNondividing.RealNamedTypeRestriction
import ConditionalKernelsNondividing.NondividingBaseNameMaps
import ConditionalKernelsNondividing.UniversalStableNonforking

/-! RAW source ordinary nondividing, including ALL elementary-extension
tests, agrees with its actual universal imaginary real-name counterpart. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => universalStructure U

/-- Promotion from the proved ambient equivalence uses only saturation
and small actual test names; source stability is not required. -/
theorem doesNotDivideInExtensions_realNames_iff
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    {Base Names : L.SortType → Type (max u v w x)}
    (base : ∀ s, Base s → U.Carrier s) (parameter : ∀ s, Names s → U.Carrier s)
    (hbase : Cardinal.mk (Σ s, Base s) < κ) (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {n : ℕ} {Γ : Context L n}
    (p : CompleteTypeSpace (V).toPrestructure (realParameter F δ h parameter) (Sum.inl ∘ Γ)) :
    DoesNotDivideOverInExtensions (realParameter F δ h base) p ↔
      DoesNotDivideOverInExtensions base (restrictRealNamedType F δ h parameter p) := by
  have hbaseV : Cardinal.mk (Σ s, realNames F Base s) < κ := by
    rw [mk_realNames]
    simpa only [Cardinal.lift_id] using hbase
  have hnamesV : Cardinal.mk (Σ s, realNames F Names s) < κ := by
    rw [mk_realNames]
    simpa only [Cardinal.lift_id] using hnames
  have hsource := doesNotDivideOver_iff_inExtensions hsat hκ.le
    (indiscernibleTestNames_small hκ hbase hnames) base (restrictRealNamedType F δ h parameter p)
  have hexpanded := doesNotDivideOver_iff_inExtensions (isSaturated_expansion hsat hκ) hκ.le
    (indiscernibleTestNames_small hκ hbaseV hnamesV) (realParameter F δ h base) p
  exact hexpanded.symm.trans ((doesNotDivideOver_realNames_iff F δ h hδ base parameter p).trans hsource)

def realBaseNameForward (A : ∀ s, Set (U.Carrier s)) :
    ∀ s, realNames F (LiftedSubsetNames U A) s →
      LiftedSubsetNames V (universalRealBase U A) s
  | .inl _, name => ULift.up ⟨name.down.1, name.down.2⟩
  | .inr _, name => nomatch name

def realBaseNameBackward (A : ∀ s, Set (U.Carrier s)) :
    ∀ s, LiftedSubsetNames V (universalRealBase U A) s →
      realNames F (LiftedSubsetNames U A) s
  | .inl _, name => ULift.up ⟨name.down.1, name.down.2⟩
  | .inr _, name => False.elim name.down.2

theorem realBaseNameForward_value (A : ∀ s, Set (U.Carrier s)) :
    ∀ s (name : realNames F (LiftedSubsetNames U A) s),
      liftedSubsetParameter V (universalRealBase U A) s (realBaseNameForward A s name) =
        realParameter F δ h (liftedSubsetParameter U A) s name
  | .inl _, _ => rfl
  | .inr _, name => nomatch name

theorem realBaseNameBackward_value (A : ∀ s, Set (U.Carrier s)) :
    ∀ s (name : LiftedSubsetNames V (universalRealBase U A) s),
      realParameter F δ h (liftedSubsetParameter U A) s (realBaseNameBackward A s name) =
        liftedSubsetParameter V (universalRealBase U A) s name
  | .inl _, _ => rfl
  | .inr _, name => False.elim name.down.2

/-- The base is the ACTUAL lifted real-base subset in V; both sides
use the original ordinary dividing tests in ALL elementary extensions. -/
theorem doesNotDivideInExtensions_actualRealBase_iff
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ) (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ s, Names s → U.Carrier s)
    (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {n : ℕ} {Γ : Context L n}
    (p : CompleteTypeSpace (V).toPrestructure (realParameter F δ h parameter) (Sum.inl ∘ Γ)) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter V (universalRealBase U A)) p ↔
      DoesNotDivideOverInExtensions (liftedSubsetParameter U A)
        (restrictRealNamedType F δ h parameter p) := by
  have hbase := doesNotDivideOverInExtensions_iff_of_baseNameMaps
    (realParameter F δ h (liftedSubsetParameter U A))
    (liftedSubsetParameter V (universalRealBase U A))
    (realBaseNameForward A) (realBaseNameBackward A)
    (realBaseNameForward_value A) (realBaseNameBackward_value A) p
  exact hbase.symm.trans (doesNotDivideInExtensions_realNames_iff hsat hκ
    (liftedSubsetParameter U A) parameter hA hnames p)

end
end ContinuousLogic.CountableImaginaryFamily

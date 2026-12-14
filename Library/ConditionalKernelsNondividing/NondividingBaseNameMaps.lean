import ConditionalKernelsNondividing.NondividingTransfer
import ConditionalKernelsNondividing.NondividingDefinableBase

/-! Ordinary dividing tests depend on the interpreted base points,
independently of which typed names enumerate them. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x

theorem doesNotDivideOverInExtensions_iff_of_baseNameMaps
    {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
    {Base Extra Names : L.SortType → Type (max u v w x)}
    (base : ∀ s, Base s → U.Carrier s) (extra : ∀ s, Extra s → U.Carrier s)
    (forward : ∀ s, Base s → Extra s) (backward : ∀ s, Extra s → Base s)
    (hforward : ∀ s name, extra s (forward s name) = base s name)
    (hbackward : ∀ s name, base s (backward s name) = extra s name)
    {n : ℕ} {Γ : Context L n} {parameter : ∀ s, Names s → U.Carrier s}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions base p ↔ DoesNotDivideOverInExtensions extra p := by
  constructor
  · intro hp V e copies hfirst hind
    apply hp V e copies hfirst
    simpa only [hforward] using hind.reindex_base forward
  · intro hp V e copies hfirst hind
    apply hp V e copies hfirst
    simpa only [hbackward] using hind.reindex_base backward

end
end ContinuousLogic.CompleteTypeSpace

import ContinuousLogic.Types.Realization

/-! Elementary maps into a completed product of extensions of a common source. -/

namespace ContinuousLogic

noncomputable section

universe u v w x y z a

namespace ReducedProduct

variable {L : Signature.{u, v, w}} {Index : Type a} (filter : Ultrafilter Index)
    {M : Prestructure.{u, v, w, x} L} (models : Index → Prestructure.{u, v, w, y} L)
    (maps : ∀ i, ElementaryEmbedding M (models i))

/-- Coordinatewise elementary maps with common domain give a raw product embedding. -/
def familyRawEmbedding : Embedding M (rawPrestructure filter models) where
  toFun s value i := maps i s value
  isometry := by
    intro s
    rw [isometry_iff_nndist_eq]
    intro b c
    change representativeNNDist filter models s (fun i => maps i s b) (fun i => maps i s c) = nndist b c
    unfold representativeNNDist
    have heq : (fun i => nndist (maps i s b) (maps i s c)) = fun _ : Index => nndist b c :=
      funext fun i => (maps i).isometry s |>.nndist_eq b c
    simpa only [heq] using
      BoundedNNRealUltralimit.const filter (L.metricBound s) (nndist b c) (M.diameter_le s b c)
  map_function := by
    intro n Γ s f b
    funext i
    exact (maps i).map_function f b
  map_predicate := by
    intro n Γ p b
    change M.predicateInterpretation p b =
      TruthValue.ultralimit filter (fun i => (models i).predicateInterpretation p (fun j => maps i (Γ j) (b j)))
    have heq : (fun i => (models i).predicateInterpretation p (fun j => maps i (Γ j) (b j))) =
        fun _ : Index => M.predicateInterpretation p b :=
      funext fun i => ((maps i).map_predicate p b).symm
    rw [heq]
    exact (Ultralimit.const filter _).symm

/-- The common-source map into the raw product is elementary by Łoś. -/
def familyRawElementaryEmbedding : ElementaryEmbedding M (rawPrestructure filter models) where
  toEmbedding := familyRawEmbedding filter models maps
  map_formula := by
    intro n Γ φ b
    rw [formula_realize_raw]
    have heq : (fun i => φ.realize (models i)
        (coordinateAssignment filter models ((familyRawEmbedding filter models maps).mapAssignment b) i)) =
        fun _ : Index => φ.realize M b :=
      funext fun i => ((maps i).map_formula φ b).symm
    rw [heq]
    exact (Ultralimit.const filter _).symm

/-- A completed ultraproduct of extensions of `M` receives an elementary map from `M`. -/
def familyCompletedElementaryEmbedding :
    ElementaryEmbedding M (completedReducedProduct filter models).toPrestructure :=
  (rawPrestructure filter models).completionElementaryEmbedding.comp
    (familyRawElementaryEmbedding filter models maps)

end ReducedProduct

namespace ParameterizedFormula

/-- Łoś for parameterized formulas with both tuples and named parameters varying
over the factors of a completed product. -/
theorem value_familyCompletedReducedProduct
    {L : Signature.{u, v, w}} {Index : Type a} (filter : Ultrafilter Index)
    (models : Index → Prestructure.{u, v, w, y} L)
    {Names : L.SortType → Type z} (parameter : ∀ i s, Names s → (models i).Carrier s)
    {n : ℕ} {Γ : Context L n} (φ : ParameterizedFormula L Names Γ)
    (tuples : ∀ i, (models i).Assignment Γ) :
    φ.value (ReducedProduct.completedReducedProduct filter models).toPrestructure
      (fun s name => (ReducedProduct.rawPrestructure filter models).completionEmbedding s
        (fun i => parameter i s name))
      ((ReducedProduct.rawPrestructure filter models).completionEmbedding.mapAssignment
        (fun j i => tuples i j)) =
      TruthValue.ultralimit filter (fun i => φ.value (models i) (parameter i) (tuples i)) := by
  let raw := ReducedProduct.rawPrestructure filter models
  let rawParameter : ∀ s, Names s → raw.Carrier s := fun s name i => parameter i s name
  let rawTuple : raw.Assignment Γ := fun j i => tuples i j
  have hassignment :
      φ.assignment (ReducedProduct.completedReducedProduct filter models).toPrestructure
        (fun s name => raw.completionEmbedding s (rawParameter s name))
        (raw.completionEmbedding.mapAssignment rawTuple) =
      raw.completionEmbedding.mapAssignment (φ.assignment raw rawParameter rawTuple) := by
    funext j
    exact ((φ.source j).map_value raw.completionElementaryEmbedding rawParameter rawTuple).symm
  unfold value
  rw [hassignment, ReducedProduct.formula_realize_completed]
  apply congrArg (TruthValue.ultralimit filter)
  funext i
  have hsource {s : L.SortType} (source : TupleVariableSource Γ Names s) :
      (source.value raw rawParameter rawTuple) i =
        source.value (models i) (parameter i) (tuples i) := by
    cases source with
    | «variable» v => cases v; rfl
    | parameter name => rfl
  congr 1
  funext j
  exact hsource (φ.source j)

end ParameterizedFormula

end

end ContinuousLogic

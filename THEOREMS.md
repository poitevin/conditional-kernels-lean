# Guide to the Lean proofs

Each entry gives the TeX label followed by links to the Lean source. The index groups definitions, supporting calculations and conclusions. For the precise hypotheses, follow the links to the declarations.

## Section 1

### Example 1.1 · An exponent cut

`ex:exponent-cut` in `sections/introduction.tex#L28`

- [`generated_nonnegative_singleton_eq_span`](ConditionalKernelsPaper/Opening.lean#L18 "NakanoLattices.BooleanNakanoSpace.generated_nonnegative_singleton_eq_span")
- [`mem_supportRatioAlgebra_singleton_iff_exponentEvent`](Library/NakanoLattices/ParameterBands/PositiveGeneratorExponent.lean#L85 "NakanoLattices.BooleanNakanoSpace.mem_supportRatioAlgebra_singleton_iff_exponentEvent")
- [`paper_exponent_component`](ConditionalKernelsPaper/Opening.lean#L73 "NakanoLattices.BooleanNakanoSpace.paper_exponent_component")

### Example 1.2 · Weighted Bernoulli law

`ex:weighted-bernoulli` in `sections/introduction.tex#L52`

- [`booleanIndicator_normalizedEventDistribution_eq_bernoulli`](Library/NakanoLattices/Conditioning/ConditionalIndicatorLaw.lean#L63 "NakanoLattices.booleanIndicator_normalizedEventDistribution_eq_bernoulli")
- [`booleanEventProbability_cut_on_atom`](Library/NakanoLattices/Conditioning/ConditionalIndicatorLaw.lean#L101 "NakanoLattices.booleanEventProbability_cut_on_atom")
- [`paper_bernoulli`](ConditionalKernelsPaper/Opening.lean#L110 "NakanoLattices.BooleanNakanoSpace.paper_bernoulli")
- [`paper_indicator_law`](ConditionalKernelsPaper/Bernoulli.lean#L51 "NakanoLattices.paper_indicator_law")
- [`constant_component_probability`](ConditionalKernelsPaper/ConstantBernoulli.lean#L149 "NakanoLattices.BooleanNakanoSpace.constant_component_probability")

### Theorem 1.3 · Nondividing in atomless Nakano lattices

`thm:intro-main` in `sections/introduction.tex#L80`

- [`nondividing`](ConditionalKernelsPaper/Nondividing.lean#L49 "ConditionalKernelsPaper.nondividing")

## Section 2

### Definition 2.1 · The Nakano lattice

`def:nakano-algebra` in `sections/scalar_calculus.tex#L87`

- [`BooleanNakanoSpace`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoNormedLattice.lean#L34 "NakanoLattices.BooleanNakanoSpace")
- [`booleanNakanoModular`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoModular.lean#L21 "NakanoLattices.booleanNakanoModular")
- [`norm_eq_gauge`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoNormedLattice.lean#L213 "NakanoLattices.BooleanNakanoSpace.norm_eq_gauge")
- [`sigmaBooleanEssentialRange`](Library/NakanoFoundations/EssentialRange.lean#L13 "NakanoLattices.sigmaBooleanEssentialRange")

### Proposition 2.2 · Completeness for the Luxemburg norm

`prop:nakano-representation` in `sections/scalar_calculus.tex#L108`

- [`mass_integer_cut_le`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoCompleteness.lean#L70 "NakanoLattices.BooleanNakanoSpace.mass_integer_cut_le")
- [`exists_isLUB_norm_le_one`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoCompleteness.lean#L104 "NakanoLattices.BooleanNakanoSpace.exists_isLUB_norm_le_one")
- [`exists_tendsto_sum_of_summable_norm`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoCompleteness.lean#L193 "NakanoLattices.BooleanNakanoSpace.exists_tendsto_sum_of_summable_norm")
- [`booleanNakanoModular_scale_bounds`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoGauge.lean#L184 "NakanoLattices.booleanNakanoModular_scale_bounds")
- [`paper_complete`](ConditionalKernelsPaper/Scalar.lean#L20 "NakanoLattices.paper_complete")

### Lemma 2.3 · Homogeneous term evaluation

`lem:term-evaluation` in `sections/scalar_calculus.tex#L346`

- [`scalar_termRealize_coordinate`](Library/NakanoLattices/ConditionalLaws/TermRatioModular.lean#L39 "NakanoLattices.BooleanNakanoSpace.scalar_termRealize_coordinate")
- [`supportRatio_termRealize`](Library/NakanoLattices/ConditionalLaws/TermRatioModular.lean#L105 "NakanoLattices.BooleanNakanoSpace.supportRatio_termRealize")
- [`continuous_termRealizer`](Library/ConditionalKernelsNondividing/TermRealizers.lean#L63 "ConditionalKernelsNondividing.continuous_termRealizer")
- [`termRealizer_smul`](Library/ConditionalKernelsNondividing/TermRealizers.lean#L72 "ConditionalKernelsNondividing.termRealizer_smul")
- [`paper_term_power`](ConditionalKernelsPaper/Terms.lean#L42 "NakanoLattices.BooleanNakanoSpace.paper_term_power")

### Lemma 2.4 · Recovering types from modulars

`lem:modular-types` in `sections/scalar_calculus.tex#L361`

- [`sSup_positiveDyadic_sublevels`](Library/ConditionalKernelsNondividing/DyadicModularNorm.lean#L53 "ConditionalKernelsNondividing.sSup_positiveDyadic_sublevels")
- [`norm_le_one_iff_modular_le_one`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoNormedLattice.lean#L341 "NakanoLattices.BooleanNakanoSpace.norm_le_one_iff_modular_le_one")
- [`modularLatticeStructure_term_modular_eq_of_dyadic`](Library/NakanoLattices/Signatures/QuantifierFreeTerms.lean#L187 "NakanoLattices.modularLatticeStructure_term_modular_eq_of_dyadic")
- [`originalBallStructure_quantifierFree_eq_iff_termModular_eq`](Library/NakanoLattices/ParameterBands/BandDisjointType.lean#L39 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_quantifierFree_eq_iff_termModular_eq")
- [`atomlessCompact_hasUniformQuantifierElimination`](Library/NakanoLattices/QuantifierElimination/CompactQuantifierElimination.lean#L88 "NakanoLattices.atomlessCompact_hasUniformQuantifierElimination")
- [`paper_type_of_dyadic_modulars`](ConditionalKernelsPaper/Terms.lean#L62 "NakanoLattices.BooleanNakanoSpace.paper_type_of_dyadic_modulars")
- [`paper_dyadic_norm`](ConditionalKernelsPaper/Terms.lean#L54 "NakanoLattices.BooleanNakanoSpace.paper_dyadic_norm")

## Section 3

### Definition 3.1 · Conditional expectation

`def:conditional-expectation` in `sections/conditioning.tex#L27`

- [`existsUnique_booleanConditionalExpectation`](Library/NakanoLattices/Conditioning/ConditionalExpectation.lean#L353 "NakanoLattices.existsUnique_booleanConditionalExpectation")
- [`exists_booleanConditioningPositiveDensity`](Library/NakanoLattices/Conditioning/ConditionalExpectation.lean#L205 "NakanoLattices.exists_booleanConditioningPositiveDensity")

### Lemma 3.2 · Expectation rules

`lem:ce-properties` in `sections/conditioning.tex#L45`

- [`booleanConditionalExpectation_pullout`](Library/NakanoLattices/Conditioning/ConditionalExpectationRules.lean#L381 "NakanoLattices.booleanConditionalExpectation_pullout")
- [`booleanConditionalExpectation_tower`](Library/NakanoLattices/Conditioning/ConditionalExpectationRules.lean#L219 "NakanoLattices.booleanConditionalExpectation_tower")
- [`booleanConditionalExpectation_antitone_isGLB`](Library/NakanoLattices/Conditioning/ConditionalExpectationOrderLimits.lean#L257 "NakanoLattices.booleanConditionalExpectation_antitone_isGLB")
- [`booleanConditionalExpectation_monotone_isLUB`](Library/NakanoLattices/Conditioning/ConditionalExpectationOrderLimits.lean#L141 "NakanoLattices.booleanConditionalExpectation_monotone_isLUB")
- [`booleanConditionalExpectation_spec`](Library/NakanoLattices/Conditioning/ConditionalExpectation.lean#L345 "NakanoLattices.booleanConditionalExpectation_spec")
- [`booleanConditionalExpectation_unique`](Library/NakanoLattices/Conditioning/ConditionalExpectation.lean#L326 "NakanoLattices.booleanConditionalExpectation_unique")
- [`booleanConditionalExpectation_add`](Library/NakanoLattices/Conditioning/ConditionalExpectationRules.lean#L180 "NakanoLattices.booleanConditionalExpectation_add")
- [`booleanConditionalExpectation_smul`](Library/NakanoLattices/Conditioning/ConditionalExpectationRules.lean#L201 "NakanoLattices.booleanConditionalExpectation_smul")
- [`booleanConditionalExpectation_fix`](Library/NakanoLattices/Conditioning/ConditionalExpectationRules.lean#L146 "NakanoLattices.booleanConditionalExpectation_fix")
- [`booleanConditionalExpectation_mono`](Library/NakanoLattices/Conditioning/ConditionalExpectationRules.lean#L154 "NakanoLattices.booleanConditionalExpectation_mono")

### Proposition 3.3 · Density and transport

`prop:ce-change-transport` in `sections/conditioning.tex#L72`

- [`booleanConditionalExpectation_withDensity`](Library/NakanoLattices/Conditioning/ConditionalExpectationDensity.lean#L241 "NakanoLattices.booleanConditionalExpectation_withDensity")
- [`booleanConditionalExpectation_transport`](Library/NakanoLattices/Conditioning/ConditionalExpectationTransport.lean#L80 "NakanoLattices.booleanConditionalExpectation_transport")
- [`map_orderIso`](Library/NakanoLattices/Conditioning/ConditionalExpectationTransport.lean#L22 "NakanoLattices.IsCountableSupClosed.map_orderIso")

### Definition 3.4 · Distribution as a test map

`def:abstract-distribution` in `sections/conditioning.tex#L112`

- [`booleanConditionalLaw`](Library/NakanoLattices/Conditioning/ConditionalDistribution.lean#L42 "NakanoLattices.booleanConditionalLaw")
- [`booleanConditionalLawIndicator_eventIntegral`](Library/NakanoLattices/Conditioning/ConditionalDistribution.lean#L83 "NakanoLattices.booleanConditionalLawIndicator_eventIntegral")

### Lemma 3.5 · Measurable arguments

`lem:measurable-arguments` in `sections/conditioning.tex#L131`

- [`pairedEventDistribution_eq_of_sameConditionalLaw`](Library/NakanoLattices/Conditioning/ConditionalDistributionArguments.lean#L86 "NakanoLattices.pairedEventDistribution_eq_of_sameConditionalLaw")
- [`booleanConditionalExpectation_eq_of_sameConditionalLaw`](Library/NakanoLattices/Conditioning/ConditionalDistributionArguments.lean#L143 "NakanoLattices.booleanConditionalExpectation_eq_of_sameConditionalLaw")
- [`paper_signedEventIntegral`](ConditionalKernelsPaper/Signed.lean#L29 "NakanoLattices.paper_signedEventIntegral")
- [`booleanPositiveEventIntegral_eq_of_sameConditionalLaw`](Library/NakanoLattices/Conditioning/ConditionalDistributionArguments.lean#L119 "NakanoLattices.booleanPositiveEventIntegral_eq_of_sameConditionalLaw")

### Proposition 3.6 · Two powers recover the exponent

`prop:single-power` in `sections/conditioning.tex#L165`

- [`booleanConditionalScale_eq_of_twoScales`](Library/NakanoLattices/Conditioning/ConditionalScaleMeasurability.lean#L112 "NakanoLattices.booleanConditionalScale_eq_of_twoScales")
- [`booleanConditionalScale_measurable_iff_twoScales`](Library/NakanoLattices/Conditioning/ConditionalScaleMeasurability.lean#L145 "NakanoLattices.booleanConditionalScale_measurable_iff_twoScales")

### Lemma 3.7 · Lower quantiles

`lem:quantiles` in `sections/conditioning.tex#L202`

- [`booleanConditionalCDF_realCut_eq_iSup_quantileCuts`](Library/NakanoLattices/Conditioning/ConditionalLowerQuantiles.lean#L207 "NakanoLattices.booleanConditionalCDF_realCut_eq_iSup_quantileCuts")
- [`booleanConditionalLowerQuantile_div`](Library/NakanoLattices/Conditioning/ConditionalQuantileDivision.lean#L76 "NakanoLattices.booleanConditionalLowerQuantile_div")
- [`booleanConditionalLowerQuantile_moment`](Library/NakanoLattices/Conditioning/ConditionalQuantileMoments.lean#L51 "NakanoLattices.booleanConditionalLowerQuantile_moment")
- [`booleanConditionalLowerQuantile_transport`](Library/NakanoLattices/Conditioning/ConditionalQuantileEquivariance.lean#L94 "NakanoLattices.booleanConditionalLowerQuantile_transport")
- [`booleanConditionalLowerQuantile_measurable`](Library/NakanoLattices/Conditioning/ConditionalLowerQuantiles.lean#L176 "NakanoLattices.booleanConditionalLowerQuantile_measurable")
- [`booleanConditionalLowerQuantile_compl_cut`](Library/NakanoLattices/Conditioning/ConditionalLowerQuantiles.lean#L183 "NakanoLattices.booleanConditionalLowerQuantile_compl_cut")
- [`booleanConditionalLowerQuantile_fix`](Library/NakanoLattices/Conditioning/ConditionalLowerQuantiles.lean#L192 "NakanoLattices.booleanConditionalLowerQuantile_fix")
- [`booleanConditionalLowerQuantile_mono_input`](Library/NakanoLattices/Conditioning/ConditionalQuantileEquivariance.lean#L30 "NakanoLattices.booleanConditionalLowerQuantile_mono_input")
- [`booleanConditionalLowerQuantile_mono_level`](Library/NakanoLattices/Conditioning/ConditionalQuantileEquivariance.lean#L38 "NakanoLattices.booleanConditionalLowerQuantile_mono_level")
- [`booleanConditionalLowerQuantile_withDensity`](Library/NakanoLattices/Conditioning/ConditionalQuantileEquivariance.lean#L55 "NakanoLattices.booleanConditionalLowerQuantile_withDensity")

### Lemma 3.8 · Quantile supports

`lem:quantile-support` in `sections/conditioning.tex#L265`

- [`booleanConditionalLowerQuantile_tuple_support`](Library/NakanoLattices/Conditioning/ConditionalQuantileSupports.lean#L222 "NakanoLattices.booleanConditionalLowerQuantile_tuple_support")
- [`booleanEventProbability_support_isLeast`](Library/NakanoLattices/Conditioning/ConditionalEventSupport.lean#L64 "NakanoLattices.booleanEventProbability_support_isLeast")
- [`booleanConditionalLowerQuantile_iSup_support`](Library/NakanoLattices/Conditioning/ConditionalQuantileSupports.lean#L213 "NakanoLattices.booleanConditionalLowerQuantile_iSup_support")

### Lemma 3.9 · Rational projections

`lem:rational-projections` in `sections/conditioning.tex#L307`

- [`finiteMeasure_eq_of_rationalProjection_Iic`](Library/NakanoFoundations/RationalProjections.lean#L21 "NakanoLattices.finiteMeasure_eq_of_rationalProjection_Iic")

### Definition 3.10 · Conditional independence

`def:conditional-independence` in `sections/conditioning.tex#L326`

- [`BooleanConditionalIndependence`](Library/NakanoLattices/Conditioning/ConditionalIndependence.lean#L95 "NakanoLattices.BooleanConditionalIndependence")

### Lemma 3.11 · Adjoining the tuple

`lem:adjoin-tuple` in `sections/conditioning.tex#L335`

- [`booleanConditionalLawAgreement_iff_adjoinTuple`](Library/NakanoLattices/Conditioning/ConditionalAdjoinTuple.lean#L94 "NakanoLattices.booleanConditionalLawAgreement_iff_adjoinTuple")

### Proposition 3.12 · Independence and equality of laws

`prop:distribution-independence` in `sections/conditioning.tex#L356`

- [`booleanConditionalLawAgreement_iff_independence`](Library/NakanoLattices/Conditioning/ConditionalLawIndependence.lean#L94 "NakanoLattices.booleanConditionalLawAgreement_iff_independence")

### Proposition 3.13 · Relative free product

`prop:abstract-relative-product` in `sections/conditioning.tex#L380`

- [`relativeProduct`](ConditionalKernelsPaper/RelativeProduct.lean#L30 "ConditionalKernelsPaper.relativeProduct")
- [`relativeVariance`](ConditionalKernelsPaper/RelativeProduct.lean#L67 "ConditionalKernelsPaper.relativeVariance")

### Proposition 3.14 · Independent copy

`prop:independent-copy` in `sections/conditioning.tex#L439`

- [`independentCopy`](ConditionalKernelsPaper/RelativeProduct.lean#L109 "ConditionalKernelsPaper.independentCopy")

### Definition 3.15 · Algebra of conditional quantiles

`def:distribution-algebra` in `sections/conditioning.tex#L471`

- [`booleanConditionalQuantileAlgebra`](Library/NakanoLattices/Conditioning/ConditionalQuantileAlgebra.lean#L33 "NakanoLattices.booleanConditionalQuantileAlgebra")

### Theorem 3.16 · Least conditioning algebra

`thm:distribution-algebra` in `sections/conditioning.tex#L478`

- [`booleanConditionalLawAgreement_iff_quantileAlgebra_le`](Library/NakanoLattices/Conditioning/ConditionalMinimalLaw.lean#L212 "NakanoLattices.booleanConditionalLawAgreement_iff_quantileAlgebra_le")
- [`booleanConditionalQuantileAlgebra_eq_testCutClosure`](Library/NakanoLattices/Conditioning/ConditionalMinimalLaw.lean#L235 "NakanoLattices.booleanConditionalQuantileAlgebra_eq_testCutClosure")
- [`booleanConditionalQuantileAlgebra_eq_singleQuantileCutClosure`](Library/NakanoLattices/Conditioning/ConditionalMinimalLaw.lean#L344 "NakanoLattices.booleanConditionalQuantileAlgebra_eq_singleQuantileCutClosure")

## Section 4

### Lemma 4.1 · Parameter band

`lem:bands` in `sections/projective_closure.tex#L17`

- [`generated_disjointComplements`](Library/NakanoLattices/ParameterBands/Support.lean#L153 "NakanoLattices.BooleanNakanoSpace.generated_disjointComplements")
- [`map_parameterProjections`](Library/NakanoLattices/ParameterBands/Support.lean#L186 "NakanoLattices.BooleanNakanoSpace.map_parameterProjections")
- [`parameterProjectionBalls_mem_definableClosure`](Library/NakanoLattices/ParameterBands/DefinableProjections.lean#L107 "NakanoLattices.BooleanNakanoSpace.parameterProjectionBalls_mem_definableClosure")

### Lemma 4.2 · Positive sums and a countable subfamily

`lem:positive-sum` in `sections/projective_closure.tex#L46`

- [`positiveSupportSum_mem`](Library/NakanoLattices/MeasureAlgebras/BooleanSupportSum.lean#L54 "NakanoLattices.positiveSupportSum_mem")
- [`booleanScalarSupport_positiveSupportSum`](Library/NakanoLattices/MeasureAlgebras/BooleanSupportSum.lean#L68 "NakanoLattices.booleanScalarSupport_positiveSupportSum")
- [`exists_countable_isLUB`](Library/NakanoLattices/MeasureAlgebras/FiniteSigmaJoins.lean#L18 "NakanoLattices.exists_countable_isLUB")
- [`paper_positive_sum`](ConditionalKernelsPaper/Supports.lean#L22 "NakanoLattices.BooleanNakanoSpace.paper_positive_sum")
- [`paper_countable_subfamily`](ConditionalKernelsPaper/Supports.lean#L32 "NakanoLattices.BooleanNakanoSpace.paper_countable_subfamily")

### Lemma 4.3 · Covering a finite tuple

`lem:principal-band-for-tuple` in `sections/projective_closure.tex#L85`

- [`principalBandForTuple`](ConditionalKernelsPaper/ParameterBands.lean#L19 "ConditionalKernelsPaper.principalBandForTuple")

### Definition 4.4 · Exponent and ratio conditions

`def:exponent-ratio-algebra` in `sections/projective_closure.tex#L107`

- [`parameterRatioAlgebra`](Library/NakanoLattices/ParameterBands/RatioAlgebra.lean#L178 "NakanoLattices.BooleanNakanoSpace.parameterRatioAlgebra")
- [`exponentCut_mem_parameterRatioAlgebra`](Library/NakanoLattices/ParameterBands/RatioAlgebra.lean#L241 "NakanoLattices.BooleanNakanoSpace.exponentCut_mem_parameterRatioAlgebra")

### Lemma 4.5 · Restrictions and limits

`lem:restrictions-and-ratio-limits` in `sections/projective_closure.tex#L121`

- [`ratioLimits`](ConditionalKernelsPaper/ParameterBands.lean#L37 "ConditionalKernelsPaper.ratioLimits")
- [`parameterRatioAlgebra_restrictions`](Library/NakanoLattices/ParameterBands/RatioTrace.lean#L117 "NakanoLattices.BooleanNakanoSpace.parameterRatioAlgebra_restrictions")
- [`mem_completeParameterRatioAlgebra_iff_sSup`](Library/NakanoLattices/ParameterBands/CompleteRatioAlgebra.lean#L116 "NakanoLattices.BooleanNakanoSpace.mem_completeParameterRatioAlgebra_iff_sSup")

### Example 4.6 · A nonprincipal band

`ex:local` in `sections/projective_closure.tex#L174`

- [`probabilityDisjointSum_parameterAlgebras`](Library/NakanoLattices/ParameterBands/DisjointSumParameterAlgebras.lean#L430 "NakanoLattices.BooleanNakanoSpace.probabilityDisjointSum_parameterAlgebras")
- [`probabilityDisjointSum_parameterAlgebras_strict`](Library/NakanoLattices/ParameterBands/DisjointSumParameterAlgebras.lean#L441 "NakanoLattices.BooleanNakanoSpace.probabilityDisjointSum_parameterAlgebras_strict")
- [`disjoint_projection_sum`](ConditionalKernelsPaper/Disjoint.lean#L34 "NakanoLattices.BooleanNakanoSpace.disjoint_projection_sum")
- [`countable_nonzero_projections`](ConditionalKernelsPaper/Disjoint.lean#L53 "NakanoLattices.BooleanNakanoSpace.countable_nonzero_projections")
- [`no_common_support`](ConditionalKernelsPaper/Disjoint.lean#L63 "NakanoLattices.BooleanNakanoSpace.no_common_support")
- [`no_sigmaFinite_on_band`](ConditionalKernelsPaper/Disjoint.lean#L74 "NakanoLattices.BooleanNakanoSpace.no_sigmaFinite_on_band")
- [`paper_component_algebras`](ConditionalKernelsPaper/ComponentAlgebra.lean#L224 "NakanoLattices.BooleanNakanoSpace.paper_component_algebras")
- [`paper_componentIso`](ConditionalKernelsPaper/ComponentAlgebra.lean#L65 "NakanoLattices.BooleanNakanoSpace.paper_componentIso")

### Lemma 4.7 · Component transport

`lem:support-transport` in `sections/projective_closure.tex#L209`

- [`supportEventHom_leftOrdContinuous`](Library/NakanoLattices/ParameterBands/SupportTransport.lean#L199 "NakanoLattices.BooleanNakanoSpace.supportEventHom_leftOrdContinuous")
- [`supportScalarMap_ratio`](Library/NakanoLattices/ParameterBands/SupportRatioTransport.lean#L142 "NakanoLattices.BooleanNakanoSpace.supportScalarMap_ratio")
- [`supportScalarMap_exponent`](Library/NakanoLattices/ParameterBands/SupportExponentTransport.lean#L83 "NakanoLattices.BooleanNakanoSpace.supportScalarMap_exponent")

### Proposition 4.8 · Product inside a model

`prop:relative-product` in `sections/projective_closure.tex#L259`

- [`relativeProductModelBallEmbedding_isElementary`](Library/NakanoLattices/ParameterBands/RelativeProductModel.lean#L255 "NakanoLattices.BooleanNakanoSpace.relativeProductModelBallEmbedding_isElementary")
- [`relativeProductVectors_eq_iff`](Library/NakanoLattices/ParameterBands/RelativeProductAssembly.lean#L210 "NakanoLattices.BooleanNakanoSpace.relativeProductVectors_eq_iff")
- [`relativeProductAnchor_weight`](Library/NakanoLattices/ParameterBands/RelativeProductComponents.lean#L191 "NakanoLattices.BooleanNakanoSpace.relativeProductAnchor_weight")
- [`relativeProduct`](ConditionalKernelsPaper/RelativeProduct.lean#L30 "ConditionalKernelsPaper.relativeProduct")
- [`relativeVariance`](ConditionalKernelsPaper/RelativeProduct.lean#L67 "ConditionalKernelsPaper.relativeVariance")
- [`relativeProductModel_models`](Library/NakanoLattices/ParameterBands/RelativeProductModel.lean#L196 "NakanoLattices.BooleanNakanoSpace.relativeProductModel_models")
- [`relativeProductVectors_anchor_eq`](Library/NakanoLattices/ParameterBands/RelativeProductAssembly.lean#L225 "NakanoLattices.BooleanNakanoSpace.relativeProductVectors_anchor_eq")
- [`relativeProductVectors_eq_of_disjoint`](Library/NakanoLattices/ParameterBands/RelativeProductAssembly.lean#L233 "NakanoLattices.BooleanNakanoSpace.relativeProductVectors_eq_of_disjoint")
- [`relativeProductVector_modular`](Library/NakanoLattices/ParameterBands/RelativeProductAssembly.lean#L140 "NakanoLattices.BooleanNakanoSpace.relativeProductVector_modular")
- [`relativeProductEmbedding_supportEvent`](Library/NakanoLattices/ParameterBands/RelativeProductComponents.lean#L179 "NakanoLattices.BooleanNakanoSpace.relativeProductEmbedding_supportEvent")
- [`copies_eq_iff`](Library/NakanoLattices/Conditioning/RelativeProductCoincidence.lean#L87 "NakanoLattices.RelativeGridCompletion.copies_eq_iff")
- [`mixed_moment`](Library/NakanoLattices/Conditioning/RelativeProductMoments.lean#L156 "NakanoLattices.RelativeGridCompletion.mixed_moment")

### Lemma 4.9 · Returning a small model

`lem:return` in `sections/projective_closure.tex#L330`

- [`exists_small_elementaryHull_extending_partialMap`](Library/NakanoLattices/ParameterBands/SmallElementaryReturn.lean#L90 "ContinuousLogic.exists_small_elementaryHull_extending_partialMap")
- [`exists_small_elementaryHull_return_over_embedding`](Library/NakanoLattices/ParameterBands/SmallElementaryReturn.lean#L153 "ContinuousLogic.exists_small_elementaryHull_return_over_embedding")
- [`exists_returnEmbedding_of_contained_dense_small_model`](Library/ConditionalKernelsNondividing/DenseModelReturn.lean#L122 "ConditionalKernelsNondividing.exists_returnEmbedding_of_contained_dense_small_model")

### Proposition 4.10 · Definable measurable multiples

`prop:definable-measurable-multiples` in `sections/projective_closure.tex#L355`

- [`realDefinableClosure_boundedParameterProduct`](Library/NakanoLattices/ParameterBands/DefinableMeasurableProducts.lean#L168 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_boundedParameterProduct")
- [`paper_exponent_component`](ConditionalKernelsPaper/Opening.lean#L73 "NakanoLattices.BooleanNakanoSpace.paper_exponent_component")
- [`realDefinableClosure_eq_closure_boundedParameterProductSums`](Library/NakanoLattices/ParameterBands/DefinableClosureProducts.lean#L50 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_eq_closure_boundedParameterProductSums")

### Lemma 4.11 · Disjoint copy

`lem:disjoint-copy` in `sections/projective_closure.tex#L390`

- [`exists_disjointTuple_over_small_elementaryModel`](Library/NakanoLattices/ParameterBands/DisjointTuple.lean#L124 "NakanoLattices.BooleanNakanoSpace.exists_disjointTuple_over_small_elementaryModel")

### Lemma 4.12 · Splitting the type

`lem:full-type` in `sections/projective_closure.tex#L404`

- [`parameterizedSameType_iff_parameterBandProjections`](Library/NakanoLattices/ParameterBands/BandDisjointType.lean#L155 "NakanoLattices.BooleanNakanoSpace.parameterizedSameType_iff_parameterBandProjections")

### Theorem 4.13 · Definable closure

`thm:dcl` in `sections/projective_closure.tex#L431`

- [`mem_realDefinableClosure_iff_exists_coveringAnchor`](Library/NakanoLattices/ParameterBands/DefinableClosureCriterion.lean#L40 "NakanoLattices.BooleanNakanoSpace.mem_realDefinableClosure_iff_exists_coveringAnchor")
- [`supportRatio_cut_mem_of_definableDenominator`](Library/NakanoLattices/ParameterBands/DefinableDenominators.lean#L97 "NakanoLattices.BooleanNakanoSpace.supportRatio_cut_mem_of_definableDenominator")
- [`realDefinableClosure_eq_closure_boundedParameterProductSums`](Library/NakanoLattices/ParameterBands/DefinableClosureProducts.lean#L50 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_eq_closure_boundedParameterProductSums")

### Corollary 4.14 · Adjoining definable vectors

`cor:algebras-after-definable-closure` in `sections/projective_closure.tex#L497`

- [`realDefinableClosure_mapsTo_boundedMultiplier`](Library/NakanoLattices/ParameterBands/BoundedMultipliers.lean#L229 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_mapsTo_boundedMultiplier")
- [`parameterRatioAlgebras_realDefinableClosure`](Library/NakanoLattices/ParameterBands/DefinableAlgebraInvariance.lean#L185 "NakanoLattices.BooleanNakanoSpace.parameterRatioAlgebras_realDefinableClosure")
- [`supportRatioAlgebra_eq_trace_of_definableAnchor`](Library/NakanoLattices/ConditionalLaws/DefinableLawTrace.lean#L67 "NakanoLattices.BooleanNakanoSpace.supportRatioAlgebra_eq_trace_of_definableAnchor")

## Section 5

### Definition 5.1 · The anchored law

`def:conditional-distribution` in `sections/conditional_kernels.tex#L39`

- [`supportConditionalLaw`](Library/NakanoLattices/ConditionalLaws/Support.lean#L38 "NakanoLattices.BooleanNakanoSpace.supportConditionalLaw")
- [`supportConditionalLawIndicator_eventIntegral`](Library/NakanoLattices/ConditionalLaws/Support.lean#L55 "NakanoLattices.BooleanNakanoSpace.supportConditionalLawIndicator_eventIntegral")

### Example 5.2 · Joint versus marginal laws

`ex:joint` in `sections/conditional_kernels.tex#L92`

- [`fairBitNames_conditional_marginals`](Library/ConditionalKernelsNondividing/FairBitAnchoredKernels.lean#L98 "ConditionalKernelsNondividing.fairBitNames_conditional_marginals")
- [`diagonalBitTuple_law_equalCoordinates`](Library/ConditionalKernelsNondividing/FairBitJointKernels.lean#L46 "ConditionalKernelsNondividing.diagonalBitTuple_law_equalCoordinates")
- [`oppositeBitTuple_law_equalCoordinates`](Library/ConditionalKernelsNondividing/FairBitJointKernels.lean#L52 "ConditionalKernelsNondividing.oppositeBitTuple_law_equalCoordinates")
- [`diagonalBitNames_norm_difference`](Library/ConditionalKernelsNondividing/FairBitNakanoWitnesses.lean#L109 "ConditionalKernelsNondividing.diagonalBitNames_norm_difference")
- [`oppositeBitNames_norm_difference`](Library/ConditionalKernelsNondividing/FairBitNakanoWitnesses.lean#L113 "ConditionalKernelsNondividing.oppositeBitNames_norm_difference")
- [`fairBitIntervalSource_marginal_kernels_eq`](Library/ConditionalKernelsNondividing/FairBitIntervalSource.lean#L86 "ConditionalKernelsNondividing.fairBitIntervalSource_marginal_kernels_eq")
- [`fairBitResidual_supported_and_residual`](Library/ConditionalKernelsNondividing/FairBitResidualBand.lean#L84 "ConditionalKernelsNondividing.fairBitResidual_supported_and_residual")
- [`fairBitIntervalExponent_hasEssentialRange`](Library/ConditionalKernelsNondividing/FairBitIntervalSource.lean#L33 "ConditionalKernelsNondividing.fairBitIntervalExponent_hasEssentialRange")
- [`paper_joint_laws`](ConditionalKernelsPaper/Joint.lean#L21 "ConditionalKernelsNondividing.paper_joint_laws")
- [`paper_residual_marginals`](ConditionalKernelsPaper/Joint.lean#L110 "ConditionalKernelsNondividing.paper_residual_marginals")
- [`paper_residual_joint`](ConditionalKernelsPaper/Joint.lean#L130 "ConditionalKernelsNondividing.paper_residual_joint")
- [`fairBitIntervalMeasure_atomless`](Library/ConditionalKernelsNondividing/FairBitIntervalSource.lean#L24 "ConditionalKernelsNondividing.fairBitIntervalMeasure_atomless")
- [`fairBitIntervalExponent_firstFactor`](Library/ConditionalKernelsNondividing/FairBitIntervalSource.lean#L27 "ConditionalKernelsNondividing.fairBitIntervalExponent_firstFactor")
- [`norm_fairBitResidualBaseName`](Library/ConditionalKernelsNondividing/FairBitResidualBand.lean#L54 "ConditionalKernelsNondividing.norm_fairBitResidualBaseName")

### Proposition 5.3 · Reconstruction integral

`prop:modular-integrals-from-distribution` in `sections/conditional_kernels.tex#L120`

- [`tupleBorelEventIntegral_split_support`](Library/NakanoLattices/ConditionalLaws/HomogeneousEventIntegral.lean#L95 "NakanoLattices.BooleanNakanoSpace.tupleBorelEventIntegral_split_support")
- [`tupleBorelEventIntegral_on_trace_eq_of_sameConditionalLaw`](Library/NakanoLattices/ConditionalLaws/HomogeneousEventIntegral.lean#L227 "NakanoLattices.BooleanNakanoSpace.tupleBorelEventIntegral_on_trace_eq_of_sameConditionalLaw")

### Lemma 5.4 · Transport of the law

`lem:conditional-distribution-transport` in `sections/conditional_kernels.tex#L160`

- [`supportEventHom_map_supportRatioAlgebra`](Library/NakanoLattices/ConditionalLaws/SupportLawTransport.lean#L51 "NakanoLattices.BooleanNakanoSpace.supportEventHom_map_supportRatioAlgebra")
- [`elementaryEmbedding_supportConditionalLaw_transport`](Library/NakanoLattices/ConditionalLaws/ElementaryLawTransport.lean#L47 "NakanoLattices.BooleanNakanoSpace.elementaryEmbedding_supportConditionalLaw_transport")

### Theorem 5.5 · Types in the parameter band

`thm:types-and-conditional-distributions` in `sections/conditional_kernels.tex#L208`

- [`sameSupportLaw_of_parameterizedSameType`](Library/NakanoLattices/ConditionalLaws/ConditionalLawTypes.lean#L139 "NakanoLattices.BooleanNakanoSpace.sameSupportLaw_of_parameterizedSameType")
- [`parameterizedSameType_iff_allCoveringAnchorLaws`](Library/NakanoLattices/ConditionalLaws/ConditionalLawTypes.lean#L223 "NakanoLattices.BooleanNakanoSpace.parameterizedSameType_iff_allCoveringAnchorLaws")
- [`parameterizedSameType_iff_exists_generatedCoveringAnchorLaw`](Library/NakanoLattices/ConditionalLaws/ConditionalLawTypes.lean#L255 "NakanoLattices.BooleanNakanoSpace.parameterizedSameType_iff_exists_generatedCoveringAnchorLaw")
- [`paper_types_in_band`](ConditionalKernelsPaper/Laws.lean#L65 "NakanoLattices.BooleanNakanoSpace.paper_types_in_band")

### Example 5.6 · An anchor outside definable closure

`ex:positive-element-outside-closure` in `sections/conditional_kernels.tex#L262`

- [`fairBitCoordinates_oneProfile_eq`](Library/ConditionalKernelsNondividing/FairBitNondefinableAnchor.lean#L95 "ConditionalKernelsNondividing.fairBitCoordinates_oneProfile_eq")
- [`fairBitBadAnchor_ratio_law`](Library/ConditionalKernelsNondividing/FairBitWeightedLaws.lean#L58 "ConditionalKernelsNondividing.fairBitBadAnchor_ratio_law")
- [`fairBitBadAnchor_trivial_kernels_ne`](Library/ConditionalKernelsNondividing/FairBitWeightedLaws.lean#L86 "ConditionalKernelsNondividing.fairBitBadAnchor_trivial_kernels_ne")
- [`fairBitBadAnchorName_not_definable`](Library/ConditionalKernelsNondividing/FairBitNondefinableAnchor.lean#L119 "ConditionalKernelsNondividing.fairBitBadAnchorName_not_definable")
- [`fairBitBadAnchor_ratio_laws_ne`](Library/ConditionalKernelsNondividing/FairBitWeightedLaws.lean#L72 "ConditionalKernelsNondividing.fairBitBadAnchor_ratio_laws_ne")
- [`fairBitBadAnchor_ae_pos`](Library/ConditionalKernelsNondividing/FairBitNondefinableAnchor.lean#L38 "ConditionalKernelsNondividing.fairBitBadAnchor_ae_pos")
- [`fairBitFlipVector_badAnchor_ne`](Library/ConditionalKernelsNondividing/FairBitNondefinableAnchor.lean#L65 "ConditionalKernelsNondividing.fairBitFlipVector_badAnchor_ne")

### Proposition 5.7 · Changing anchors

`prop:change-of-positive-element` in `sections/conditional_kernels.tex#L278`

- [`booleanConditionalExpectation_changeDefinableAnchors`](Library/NakanoLattices/ConditionalLaws/DefinableAnchorDensity.lean#L80 "NakanoLattices.BooleanNakanoSpace.booleanConditionalExpectation_changeDefinableAnchors")
- [`supportConditionalLaw_changeDefinableAnchors`](Library/NakanoLattices/ConditionalLaws/DefinableAnchorLaw.lean#L46 "NakanoLattices.BooleanNakanoSpace.supportConditionalLaw_changeDefinableAnchors")
- [`supportConditionalLaw_changeDefinableAnchors_newPart`](Library/NakanoLattices/ConditionalLaws/DefinableAnchorLaw.lean#L93 "NakanoLattices.BooleanNakanoSpace.supportConditionalLaw_changeDefinableAnchors_newPart")

### Theorem 5.8 · Algebra after adjoining a tuple

`thm:generation` in `sections/conditional_kernels.tex#L346`

- [`supportRatioAlgebra_union_range`](Library/NakanoLattices/ConditionalLaws/AdjoinedRatioAlgebra.lean#L43 "NakanoLattices.BooleanNakanoSpace.supportRatioAlgebra_union_range")
- [`paper_definable_trace`](ConditionalKernelsPaper/Adjoin.lean#L57 "NakanoLattices.BooleanNakanoSpace.paper_definable_trace")
- [`paper_adjoined_algebra`](ConditionalKernelsPaper/Adjoin.lean#L76 "NakanoLattices.BooleanNakanoSpace.paper_adjoined_algebra")

### Proposition 5.9 · Law of the definable hull

`prop:hull-distributions` in `sections/conditional_kernels.tex#L377`

- [`supportConditionalLaw_agreement_iff_adjoined`](Library/NakanoLattices/ConditionalLaws/AdjoinedRatioAlgebra.lean#L66 "NakanoLattices.BooleanNakanoSpace.supportConditionalLaw_agreement_iff_adjoined")
- [`supportConditionalLaw_agreement_changeDefinableAnchors_of_definable`](Library/NakanoLattices/ConditionalLaws/DefinableLawAgreement.lean#L313 "NakanoLattices.BooleanNakanoSpace.supportConditionalLaw_agreement_changeDefinableAnchors_of_definable")
- [`paper_law_of_hull`](ConditionalKernelsPaper/Laws.lean#L93 "NakanoLattices.BooleanNakanoSpace.paper_law_of_hull")

## Section 6

### Theorem 6.1 · Prescribed conditional distribution

`thm:prescribed-distribution-extension` in `sections/geometric_extensions.tex#L43`

- [`exists_prescribedConditionalLaw`](Library/NakanoLattices/Nondividing/PrescribedLaw.lean#L339 "NakanoLattices.BooleanNakanoSpace.exists_prescribedConditionalLaw")
- [`paper_prescribed_law`](ConditionalKernelsPaper/Laws.lean#L113 "NakanoLattices.BooleanNakanoSpace.paper_prescribed_law")
- [`exists_prescribedLaw_over_small_originalModel`](Library/NakanoLattices/Nondividing/PrescribedLaw.lean#L179 "NakanoLattices.BooleanNakanoSpace.exists_prescribedLaw_over_small_originalModel")

### Corollary 6.2 · Uniqueness of the supported type

`cor:prescribed-distribution-uniqueness` in `sections/geometric_extensions.tex#L127`

- [`parameterizedSameType_of_sameSupportLaw`](Library/NakanoLattices/ConditionalLaws/ConditionalLawTypes.lean#L111 "NakanoLattices.BooleanNakanoSpace.parameterizedSameType_of_sameSupportLaw")
- [`bandLawExtension_iff_changeCoveringAnchor`](Library/NakanoLattices/Nondividing/BandLawExtension.lean#L300 "NakanoLattices.BooleanNakanoSpace.bandLawExtension_iff_changeCoveringAnchor")
- [`paper_supported_unique`](ConditionalKernelsPaper/Laws.lean#L130 "NakanoLattices.BooleanNakanoSpace.paper_supported_unique")

### Definition 6.3 · Geometric extension

`def:band-and-distribution-extension` in `sections/geometric_extensions.tex#L164`

- [`IsBandLawExtension`](Library/NakanoLattices/Nondividing/BandLawExtension.lean#L48 "NakanoLattices.BooleanNakanoSpace.IsBandLawExtension")
- [`lawAgreement_zeroAnchor`](Library/NakanoLattices/Nondividing/BandLawExtension.lean#L326 "NakanoLattices.BooleanNakanoSpace.lawAgreement_zeroAnchor")
- [`PreservesBandAndLaw`](ConditionalKernelsPaper/Geometry.lean#L50 "NakanoLattices.BooleanNakanoSpace.PreservesBandAndLaw")
- [`realizations`](ConditionalKernelsPaper/Geometry.lean#L68 "NakanoLattices.BooleanNakanoSpace.PreservesBandAndLaw.realizations")

### Theorem 6.4 · Unique geometric extension

`thm:band-and-distribution-extension` in `sections/geometric_extensions.tex#L186`

- [`exists_unique_bandLawExtension`](Library/NakanoLattices/Nondividing/BandLawExtension.lean#L251 "NakanoLattices.BooleanNakanoSpace.exists_unique_bandLawExtension")
- [`exists_unique_bandExtension_of_zero_projection`](Library/NakanoLattices/Nondividing/BandLawExtension.lean#L339 "NakanoLattices.BooleanNakanoSpace.exists_unique_bandExtension_of_zero_projection")
- [`existsUnique_geometricExtension`](ConditionalKernelsPaper/Geometry.lean#L95 "NakanoLattices.BooleanNakanoSpace.existsUnique_geometricExtension")

### Proposition 6.5 · Coherence

`prop:coherence` in `sections/geometric_extensions.tex#L227`

- [`bandLawExtension_sameType_restriction`](Library/NakanoLattices/Nondividing/BandLawCoherence.lean#L245 "NakanoLattices.BooleanNakanoSpace.bandLawExtension_sameType_restriction")

### Proposition 6.6 · Equivariance

`prop:equivariance` in `sections/geometric_extensions.tex#L248`

- [`bandLawExtension_sameType_automorphism_image`](Library/NakanoLattices/Nondividing/BandLawCoherence.lean#L263 "NakanoLattices.BooleanNakanoSpace.bandLawExtension_sameType_automorphism_image")

## Section 7

### Proposition 7.1 · Global extension

`prop:global` in `sections/nondividing.tex#L8`

- [`exists_invariant_globalBandLawType`](Library/NakanoLattices/Nondividing/GlobalBandLaw.lean#L252 "NakanoLattices.BooleanNakanoSpace.exists_invariant_globalBandLawType")
- [`HasBandLawRestrictions`](Library/NakanoLattices/Nondividing/GlobalBandLaw.lean#L41 "NakanoLattices.BooleanNakanoSpace.HasBandLawRestrictions")

### Lemma 7.2 · Extension to imaginary parameters

`lem:imaginary-extension` in `sections/nondividing.tex#L59`

- [`real_globalType_existsUnique_imaginaryExtension`](Library/NakanoLattices/Nondividing/StableStationarity.lean#L74 "ContinuousLogic.CountableImaginaryFamily.real_globalType_existsUnique_imaginaryExtension")
- [`real_globalType_imaginaryExtension_automorphism`](Library/NakanoLattices/Nondividing/StableStationarity.lean#L82 "ContinuousLogic.CountableImaginaryFamily.real_globalType_imaginaryExtension_automorphism")

### Lemma 7.3 · Invariance implies nondividing

`lem:invariant-nd` in `sections/nondividing.tex#L79`

- [`restriction_passesAmbientFiniteClosedConjunctionTests`](Library/NakanoLattices/Nondividing/DividingTests.lean#L117 "ContinuousLogic.CompleteTypeSpace.IsInvariantOver.restriction_passesAmbientFiniteClosedConjunctionTests")
- [`passesAmbientFiniteClosedConjunctionTests_iff_inExtensions`](Library/NakanoLattices/Nondividing/DividingTests.lean#L103 "ContinuousLogic.CompleteTypeSpace.passesAmbientFiniteClosedConjunctionTests_iff_inExtensions")

### Lemma 7.4 · Nonforking versus nondividing

`lem:nf-nd` in `sections/nondividing.tex#L96`

- [`real_passesAmbientFiniteClosedConjunctionTests_iff_exists_algebraicInvariantExtension`](Library/NakanoLattices/Nondividing/StableStationarity.lean#L47 "ContinuousLogic.CountableImaginaryFamily.real_passesAmbientFiniteClosedConjunctionTests_iff_exists_algebraicInvariantExtension")
- [`paper_nonforking_iff_nondividing`](ConditionalKernelsPaper/Stationarity.lean#L43 "ContinuousLogic.CountableImaginaryFamily.paper_nonforking_iff_nondividing")
- [`doesNotDivide_iff_exists_algebraicInvariantExtension`](Library/ConditionalKernelsNondividing/UniversalStableNonforking.lean#L65 "ContinuousLogic.CountableImaginaryFamily.doesNotDivide_iff_exists_algebraicInvariantExtension")
- [`existsUnique_invariantExtension_algebraicClosure`](Library/ConditionalKernelsNondividing/UniversalStableNonforking.lean#L50 "ContinuousLogic.CountableImaginaryFamily.existsUnique_invariantExtension_algebraicClosure")

### Theorem 7.5 · Stationarity from invariance

`thm:bridge` in `sections/nondividing.tex#L134`

- [`real_doesNotDivideOverInExtensions_iff_eq_invariant_restriction`](Library/NakanoLattices/Nondividing/StableStationarity.lean#L91 "ContinuousLogic.CountableImaginaryFamily.real_doesNotDivideOverInExtensions_iff_eq_invariant_restriction")
- [`real_existsUnique_algebraicRestriction_of_invariant`](Library/NakanoLattices/Nondividing/StableStationarity.lean#L110 "ContinuousLogic.CountableImaginaryFamily.real_existsUnique_algebraicRestriction_of_invariant")
- [`real_existsUnique_global_nonforkingExtension_of_invariant`](Library/ConditionalKernelsNondividing/GeneralStableRealBridge.lean#L209 "ContinuousLogic.CountableImaginaryFamily.real_existsUnique_global_nonforkingExtension_of_invariant")
- [`paper_stationarity`](ConditionalKernelsPaper/Stationarity.lean#L52 "ContinuousLogic.CountableImaginaryFamily.paper_stationarity")

### Theorem 7.6 · Finite tuples and the specified extension

`thm:finite-nondividing` in `sections/nondividing.tex#L172`

- [`geometricExtension_iff_nondividing`](ConditionalKernelsPaper/Extension.lean#L65 "NakanoLattices.BooleanNakanoSpace.geometricExtension_iff_nondividing")
- [`paper_definableAnchor`](ConditionalKernelsPaper/Extension.lean#L112 "NakanoLattices.BooleanNakanoSpace.paper_definableAnchor")
- [`paper_zeroProjection`](ConditionalKernelsPaper/Extension.lean#L135 "NakanoLattices.BooleanNakanoSpace.paper_zeroProjection")
- [`paper_unique_nondividing`](ConditionalKernelsPaper/Extension.lean#L90 "NakanoLattices.BooleanNakanoSpace.paper_unique_nondividing")
- [`paper_generatedAnchor`](ConditionalKernelsPaper/Extension.lean#L97 "NakanoLattices.BooleanNakanoSpace.paper_generatedAnchor")

### Example 7.7 · Empty base

`ex:disjoint-from-larger-band` in `sections/nondividing.tex#L227`

- [`paper_emptyBase`](ConditionalKernelsPaper/Extension.lean#L146 "NakanoLattices.BooleanNakanoSpace.paper_emptyBase")

## Section 8

### Lemma 8.1 · Definable closure on both sides

`lem:ordinary-dcl` in `sections/arbitrary_sets.tex#L11`

- [`familyDoesNotDivideOverInExtensions_iff_definableClosure_of_small_defining_family`](Library/ConditionalKernelsNondividing/DefinableClosureNondividingSupport.lean#L44 "ContinuousLogic.familyDoesNotDivideOverInExtensions_iff_definableClosure_of_small_defining_family")

### Theorem 8.2 · Small sets

`thm:arbitrary-sets` in `sections/arbitrary_sets.tex#L40`

- [`familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions_definableClosure`](Library/NakanoLattices/Nondividing/SmallSets.lean#L142 "NakanoLattices.BooleanNakanoSpace.familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions_definableClosure")
- [`finiteTupleBandLawConditions_iff_definableClosure_right`](Library/NakanoLattices/Nondividing/SmallSets.lean#L120 "NakanoLattices.BooleanNakanoSpace.finiteTupleBandLawConditions_iff_definableClosure_right")
- [`familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions`](Library/NakanoLattices/Nondividing/SmallSets.lean#L92 "NakanoLattices.BooleanNakanoSpace.familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions")
- [`paper_family`](ConditionalKernelsPaper/SmallSets.lean#L79 "NakanoLattices.BooleanNakanoSpace.paper_family")
- [`paper_smallSets`](ConditionalKernelsPaper/SmallSets.lean#L89 "NakanoLattices.BooleanNakanoSpace.paper_smallSets")

### Corollary 8.3 · Symmetric independence

`cor:symmetric-nondividing` in `sections/arbitrary_sets.tex#L69`

- [`familyDoesNotDivideOverInExtensions_iff_parameterSupport_and_independence`](Library/NakanoLattices/Nondividing/ParameterIndependence.lean#L213 "NakanoLattices.BooleanNakanoSpace.familyDoesNotDivideOverInExtensions_iff_parameterSupport_and_independence")

## Section 9

### Proposition 9.1 · Definable slices

`prop:slice-vector` in `sections/canonical_bases.tex#L30`

- [`conditionalSlice_mem_realDefinableClosure`](Library/NakanoLattices/CanonicalBases/DefinableSlices.lean#L74 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_mem_realDefinableClosure")
- [`conditionalSlice_eq_at_definableAnchor`](Library/NakanoLattices/CanonicalBases/DefinableSliceAnchors.lean#L101 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_eq_at_definableAnchor")
- [`conditionalSlice_modular_le`](Library/NakanoLattices/CanonicalBases/ConditionalSlices.lean#L119 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_modular_le")
- [`conditionalSlice_norm_le`](Library/NakanoLattices/CanonicalBases/ConditionalSlices.lean#L229 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_norm_le")

### Proposition 9.2 · Naturality of slices

`prop:slice-transport` in `sections/canonical_bases.tex#L78`

- [`conditionalSlice_map_automorphism`](Library/NakanoLattices/CanonicalBases/SliceNaturality.lean#L72 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_map_automorphism")
- [`conditionalSlice_realDefinableClosure`](Library/NakanoLattices/CanonicalBases/SliceNaturality.lean#L195 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_realDefinableClosure")
- [`conditionalSlice_eq_of_singleton_type_eq`](Library/NakanoLattices/CanonicalBases/SliceNaturality.lean#L135 "NakanoLattices.BooleanNakanoSpace.conditionalSlice_eq_of_singleton_type_eq")

### Theorem 9.3 · Nonforking from slices

`thm:slice-criterion` in `sections/canonical_bases.tex#L147`

- [`realizedType_doesNotDivide_iff_latticeTermSlices`](Library/NakanoLattices/CanonicalBases/SliceCriterion.lean#L346 "NakanoLattices.BooleanNakanoSpace.realizedType_doesNotDivide_iff_latticeTermSlices")
- [`realizedType_doesNotDivide_iff_rationalLinearSlices`](Library/NakanoLattices/CanonicalBases/SliceCriterion.lean#L213 "NakanoLattices.BooleanNakanoSpace.realizedType_doesNotDivide_iff_rationalLinearSlices")
- [`realizedType_doesNotDivide_iff_identitySlices`](Library/NakanoLattices/CanonicalBases/SliceCriterion.lean#L264 "NakanoLattices.BooleanNakanoSpace.realizedType_doesNotDivide_iff_identitySlices")
- [`paper_nonforking_iff_latticeTermSlices`](ConditionalKernelsPaper/Slices.lean#L67 "NakanoLattices.BooleanNakanoSpace.paper_nonforking_iff_latticeTermSlices")
- [`paper_nonforking_iff_rationalLinearSlices`](ConditionalKernelsPaper/Slices.lean#L80 "NakanoLattices.BooleanNakanoSpace.paper_nonforking_iff_rationalLinearSlices")
- [`paper_nonforking_iff_identitySlices`](ConditionalKernelsPaper/Slices.lean#L92 "NakanoLattices.BooleanNakanoSpace.paper_nonforking_iff_identitySlices")
- [`parameterProjections_eq_iff_coordinateSliceSupport_le`](Library/NakanoLattices/CanonicalBases/SliceSupportSum.lean#L157 "NakanoLattices.BooleanNakanoSpace.parameterProjections_eq_iff_coordinateSliceSupport_le")

### Theorem 9.4 · Countable real canonical bases

`thm:real-canonical-bases` in `sections/canonical_bases.tex#L254`

- [`realCanonicalBases_fullTerm_and_rationalLinear`](Library/NakanoLattices/CanonicalBases/RealSliceBases.lean#L225 "NakanoLattices.BooleanNakanoSpace.realCanonicalBases_fullTerm_and_rationalLinear")
- [`isRealCanonicalBase_identitySlices`](Library/NakanoLattices/CanonicalBases/RealSliceBases.lean#L253 "NakanoLattices.BooleanNakanoSpace.isRealCanonicalBase_identitySlices")
- [`realDefinableClosure_fullTermSliceParameters_eq_rationalLinear`](Library/NakanoLattices/CanonicalBases/SliceFamilies.lean#L263 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_fullTermSliceParameters_eq_rationalLinear")
- [`fullTermSlices_interdefinable_with_canonicalParameters`](Library/NakanoLattices/CanonicalBases/ImaginarySliceBases.lean#L99 "NakanoLattices.BooleanNakanoSpace.fullTermSlices_interdefinable_with_canonicalParameters")

### Corollary 9.5 · Least real base

`cor:minimal-real-base` in `sections/canonical_bases.tex#L297`

- [`realizedType_doesNotDivide_over_realSet_iff_sliceClosure_subset`](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L97 "NakanoLattices.BooleanNakanoSpace.realizedType_doesNotDivide_over_realSet_iff_sliceClosure_subset")
- [`isLeast_realDefinablyClosed_nondividingBase`](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L118 "NakanoLattices.BooleanNakanoSpace.isLeast_realDefinablyClosed_nondividingBase")
- [`realDefinableClosure_fullTermSlices_eq_zero_of_zero_projection`](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L192 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_fullTermSlices_eq_zero_of_zero_projection")

### Proposition 9.6 · One weighted algebra

`prop:least-base-one-algebra` in `sections/canonical_bases.tex#L327`

- [`realSliceBase_eq_weightedProducts`](Library/NakanoLattices/CanonicalBases/RealBaseAlgebra.lean#L215 "NakanoLattices.BooleanNakanoSpace.realSliceBase_eq_weightedProducts")
- [`exists_realSliceVector_of_weightedProduct`](Library/NakanoLattices/CanonicalBases/RealBaseAlgebra.lean#L242 "NakanoLattices.BooleanNakanoSpace.exists_realSliceVector_of_weightedProduct")
- [`paper_least_weighted_base`](ConditionalKernelsPaper/WeightedBase.lean#L68 "NakanoLattices.BooleanNakanoSpace.paper_least_weighted_base")

### Lemma 9.7 · Small tuples over a model

`lem:small-tuple-cb` in `sections/canonical_bases.tex#L424`

- [`existsUnique_smallModel_indexedGlobalExtension_with_fullTermSlices`](Library/NakanoLattices/CanonicalBases/SmallTupleSliceBases.lean#L169 "NakanoLattices.BooleanNakanoSpace.existsUnique_smallModel_indexedGlobalExtension_with_fullTermSlices")

### Proposition 9.8 · One positive generator

`prop:positive-generator` in `sections/canonical_bases.tex#L474`

- [`range_positiveGeneratorIsometry_eq_realDefinableClosure`](Library/NakanoLattices/ParameterBands/PositiveGeneratorIsometry.lean#L220 "NakanoLattices.BooleanNakanoSpace.range_positiveGeneratorIsometry_eq_realDefinableClosure")
- [`positiveGeneratorBallEmbedding_isElementary_iff`](Library/NakanoLattices/ParameterBands/PositiveGeneratorConverse.lean#L61 "NakanoLattices.BooleanNakanoSpace.positiveGeneratorBallEmbedding_isElementary_iff")
- [`range_positiveGeneratorIsometry_subset_elementaryImage`](Library/NakanoLattices/ParameterBands/PositiveGeneratorElementary.lean#L138 "NakanoLattices.BooleanNakanoSpace.range_positiveGeneratorIsometry_subset_elementaryImage")
- [`mem_range_positiveGeneratorIsometry`](Library/NakanoLattices/ParameterBands/PositiveGeneratorElementary.lean#L152 "NakanoLattices.BooleanNakanoSpace.mem_range_positiveGeneratorIsometry")
- [`positiveGeneratorIsometry_modular`](Library/NakanoLattices/ParameterBands/PositiveGeneratorIsometry.lean#L203 "NakanoLattices.BooleanNakanoSpace.positiveGeneratorIsometry_modular")

### Proposition 9.9 · Exponent regions

`prop:positive-base-regions` in `sections/canonical_bases.tex#L530`

- [`positiveSingletonExponentBasesOrderIso`](Library/NakanoLattices/CanonicalBases/ExponentRegionBases.lean#L337 "NakanoLattices.BooleanNakanoSpace.positiveSingletonExponentBasesOrderIso")
- [`realDefinableClosure_fullTermSlices_eq_activeRegion`](Library/NakanoLattices/CanonicalBases/ActiveExponentBases.lean#L264 "NakanoLattices.BooleanNakanoSpace.realDefinableClosure_fullTermSlices_eq_activeRegion")
- [`realizedType_doesNotDivide_over_exponentRegion_iff`](Library/NakanoLattices/CanonicalBases/ActiveExponentBases.lean#L275 "NakanoLattices.BooleanNakanoSpace.realizedType_doesNotDivide_over_exponentRegion_iff")
- [`activeExponentComponent_interdefinable_with_canonicalParameters`](Library/NakanoLattices/CanonicalBases/ActiveExponentBases.lean#L341 "NakanoLattices.BooleanNakanoSpace.activeExponentComponent_interdefinable_with_canonicalParameters")

### Example 9.10 · Diffuse one-generator example

`ex:diffuse-positive-base` in `sections/canonical_bases.tex#L604`

- [`halfVector_leastRealBase`](ConditionalKernelsPaper/Diffuse.lean#L278 "NakanoLattices.NormalizedLebesgueProduct.halfVector_leastRealBase")
- [`halfVector_image_nonalgebraic_over_unit`](ConditionalKernelsPaper/Diffuse.lean#L296 "NakanoLattices.NormalizedLebesgueProduct.halfVector_image_nonalgebraic_over_unit")
- [`norm_halfCopy_sub_lowerBound`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueCopies.lean#L260 "NakanoLattices.NormalizedLebesgueProduct.norm_halfCopy_sub_lowerBound")
- [`imageCylinderDefinableBase_models_iff`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueRegionModels.lean#L137 "NakanoLattices.NormalizedLebesgueProduct.imageCylinderDefinableBase_models_iff")
- [`cutModular_halfCopy_sub`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueCopies.lean#L244 "NakanoLattices.NormalizedLebesgueProduct.cutModular_halfCopy_sub")
- [`halfVector_zero_of_null`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueCopies.lean#L222 "NakanoLattices.NormalizedLebesgueProduct.halfVector_zero_of_null")
- [`halfCopy_profiles_eq_original`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueCopies.lean#L358 "NakanoLattices.NormalizedLebesgueProduct.halfCopy_profiles_eq_original")
- [`halfVector_sliceAtProductUnit`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueQuantiles.lean#L345 "NakanoLattices.NormalizedLebesgueProduct.halfVector_sliceAtProductUnit")
- [`rectangle_probability_half`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueQuantiles.lean#L82 "NakanoLattices.NormalizedLebesgueProduct.rectangle_probability_half")
- [`rectangle_probability_zero_add_one`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueQuantiles.lean#L93 "NakanoLattices.NormalizedLebesgueProduct.rectangle_probability_zero_add_one")
- [`halfEvent_cylinder_mass`](Library/NakanoLattices/CanonicalBases/NormalizedLebesgueQuantiles.lean#L163 "NakanoLattices.NormalizedLebesgueProduct.halfEvent_cylinder_mass")
- [`halfVector_monster_slices`](ConditionalKernelsPaper/Diffuse.lean#L160 "NakanoLattices.NormalizedLebesgueProduct.halfVector_monster_slices")
- [`paper_indicator_law`](ConditionalKernelsPaper/Bernoulli.lean#L51 "NakanoLattices.paper_indicator_law")
- [`paper_singleton_slice`](ConditionalKernelsPaper/Diffuse.lean#L47 "NakanoLattices.BooleanNakanoSpace.paper_singleton_slice")
- [`weightOn_mass_of_indicator`](Library/NakanoLattices/Conditioning/IndicatorQuantiles.lean#L32 "NakanoLattices.weightOn_mass_of_indicator")
- [`booleanConditionalLowerQuantile_indicator`](Library/NakanoLattices/Conditioning/IndicatorQuantiles.lean#L111 "NakanoLattices.booleanConditionalLowerQuantile_indicator")

## Section 10

### Theorem 10.1 · Weak elimination in every model

`thm:weak-ei` in `sections/imaginaries.tex#L21`

- [`countable_weak_code_all_sorts`](Library/NakanoLattices/MetricImaginaries/WeakElimination.lean#L77 "NakanoLattices.MetricImaginaries.countable_weak_code_all_sorts")
- [`weak_elimination`](Library/NakanoLattices/MetricImaginaries/WeakElimination.lean#L85 "NakanoLattices.MetricImaginaries.weak_elimination")

### Proposition 10.2 · Failure of full elimination

`prop:no-full-ei` in `sections/imaginaries.tex#L90`

- [`exists_witness`](Library/NakanoLattices/MetricImaginaries/BinaryProductWitness.lean#L109 "NakanoLattices.MetricImaginaries.BinaryProduct.exists_witness")
- [`weak_code`](Library/NakanoLattices/MetricImaginaries/PairWeakCode.lean#L132 "NakanoLattices.MetricImaginaries.Unordered.weak_code")
- [`not_full_elimination`](Library/NakanoLattices/MetricImaginaries/BinaryProductWitness.lean#L118 "NakanoLattices.MetricImaginaries.BinaryProduct.not_full_elimination")
- [`exponent_distribution`](Library/NakanoLattices/MetricImaginaries/BinaryProductRange.lean#L35 "NakanoLattices.MetricImaginaries.BinaryProduct.exponent_distribution")
- [`positive_open`](Library/NakanoLattices/MetricImaginaries/BinaryProductLaw.lean#L43 "NakanoLattices.MetricImaginaries.BinaryProduct.positive_open")

## Appendix A

### Lemma A.1 · Joint Borel evaluation

`lem:joint-borel-values` in `sections/scalar_descent.tex#L10`

- [`intrinsicJointBorel_unique`](Library/NakanoLattices/MeasureAlgebras/IntrinsicJointBorel.lean#L344 "NakanoLattices.intrinsicJointBorel_unique")
- [`intrinsicJointBorelApply_comp`](Library/NakanoLattices/MeasureAlgebras/IntrinsicBorelOperations.lean#L68 "NakanoLattices.intrinsicJointBorelApply_comp")

### Lemma A.2 · Boolean homomorphisms

`lem:boolean-transport` in `sections/scalar_descent.tex#L64`

- [`intrinsicScalarMap_jointBorelValue`](Library/NakanoLattices/MeasureAlgebras/BooleanScalarTransport.lean#L23 "NakanoLattices.intrinsicScalarMap_jointBorelValue")
- [`intrinsicScalarMap_jointBorelApply`](Library/NakanoLattices/MeasureAlgebras/BooleanScalarTransport.lean#L35 "NakanoLattices.intrinsicScalarMap_jointBorelApply")
- [`intrinsicScalarOrderIsoOfBooleanIso`](Library/NakanoFoundations/BooleanOrderIso.lean#L24 "NakanoLattices.intrinsicScalarOrderIsoOfBooleanIso")
- [`paper_algebra_map`](ConditionalKernelsPaper/Transport.lean#L21 "NakanoLattices.paper_algebra_map")
- [`paper_subspace_transport`](ConditionalKernelsPaper/Transport.lean#L40 "NakanoLattices.paper_subspace_transport")

## Additional passages

### Comparison with a supplied function lattice

`subsec:representations` in `sections/scalar_calculus.tex#L158`

- [`paper_cut_order`](ConditionalKernelsPaper/Scalar.lean#L119 "NakanoLattices.paper_cut_order")
- [`paper_essential_range`](ConditionalKernelsPaper/Scalar.lean#L124 "NakanoLattices.paper_essential_range")
- [`paper_modular`](ConditionalKernelsPaper/Scalar.lean#L132 "NakanoLattices.paper_modular")
- [`paper_gauge`](ConditionalKernelsPaper/Scalar.lean#L157 "NakanoLattices.paper_gauge")
- [`exists_measurable_of_rationalCuts_quotient`](Library/NakanoLattices/MeasureAlgebras/RationalCutsQuotient.lean#L150 "NakanoLattices.exists_measurable_of_rationalCuts_quotient")
- [`intrinsicJointBorel_of_coordinate`](Library/NakanoLattices/MeasureAlgebras/BooleanScalarOrder.lean#L191 "NakanoLattices.intrinsicJointBorel_of_coordinate")
- [`booleanScalarSmul_coordinate`](Library/NakanoLattices/MeasureAlgebras/BooleanScalarOrder.lean#L241 "NakanoLattices.booleanScalarSmul_coordinate")
- [`booleanScalarAdd_coordinate`](Library/NakanoLattices/MeasureAlgebras/BooleanScalarOrder.lean#L245 "NakanoLattices.booleanScalarAdd_coordinate")
- [`booleanScalarAbs_coordinate`](Library/NakanoLattices/MeasureAlgebras/BooleanScalarOrder.lean#L237 "NakanoLattices.booleanScalarAbs_coordinate")
- [`paper_quotient_onto`](ConditionalKernelsPaper/Scalar.lean#L145 "NakanoLattices.paper_quotient_onto")

### Quantifier elimination in the Banach-lattice reduct, Section 2.4, lines 221–228

`subsec:types` in `sections/scalar_calculus.tex#L179`

- [`positive_qf`](ConditionalKernelsPaper/ReductFormula.lean#L56 "NakanoLattices.NormReduct.positive_qf")
- [`splitFormula`](ConditionalKernelsPaper/ReductFormula.lean#L28 "NakanoLattices.NormReduct.splitFormula")
- [`split_value`](ConditionalKernelsPaper/ReductFormula.lean#L78 "NakanoLattices.NormReduct.split_value")
- [`halfNorm_strict`](ConditionalKernelsPaper/ReductBands.lean#L18 "NakanoLattices.NormReduct.halfNorm_strict")
- [`split_bound`](ConditionalKernelsPaper/ReductBands.lean#L32 "NakanoLattices.NormReduct.split_bound")
- [`powerFormula`](ConditionalKernelsPaper/ReductBands.lean#L65 "NakanoLattices.NormReduct.powerFormula")
- [`constant_modular_qf`](ConditionalKernelsPaper/ReductBands.lean#L78 "NakanoLattices.NormReduct.constant_modular_qf")
- [`level_witness`](ConditionalKernelsPaper/ReductExample.lean#L48 "NakanoLattices.MetricImaginaries.BinaryProduct.level_witness")
- [`reduct_witnesses`](ConditionalKernelsPaper/ReductExample.lean#L114 "NakanoLattices.MetricImaginaries.BinaryProduct.reduct_witnesses")
- [`reduct_no_qe`](ConditionalKernelsPaper/ReductExample.lean#L138 "NakanoLattices.MetricImaginaries.BinaryProduct.reduct_no_qe")

### Finite cuts and σ-finite support

`eq:finite-cuts` in `sections/scalar_calculus.tex#L321`

- [`mass_cut_mul_lowerPower_le_modular`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoCompleteness.lean#L29 "NakanoLattices.BooleanNakanoSpace.mass_cut_mul_lowerPower_le_modular")
- [`paper_finite_cuts`](ConditionalKernelsPaper/Scalar.lean#L33 "NakanoLattices.paper_finite_cuts")
- [`paper_sigmaFinite_support`](ConditionalKernelsPaper/Scalar.lean#L86 "NakanoLattices.paper_sigmaFinite_support")

### Splitting the modular

`eq:modular-splitting` in `sections/scalar_calculus.tex#L327`

- [`modular_eventProjection`](Library/NakanoLattices/MeasureAlgebras/BooleanNakanoEventPieces.lean#L253 "NakanoLattices.BooleanNakanoSpace.modular_eventProjection")

### Weighted Bernoulli components, dividing and the common least base in Sections 5–7 and 9

`eq:weighted-components` in `sections/conditional_kernels.tex#L72`

- [`paper_weighted_threshold`](ConditionalKernelsPaper/Thresholds.lean#L16 "NakanoLattices.paper_weighted_threshold")
- [`paper_constant_probability`](ConditionalKernelsPaper/Thresholds.lean#L55 "NakanoLattices.paper_constant_probability")
- [`paper_rectangle_probability`](ConditionalKernelsPaper/Columns.lean#L59 "NakanoLattices.NormalizedLebesgueProduct.paper_rectangle_probability")
- [`tilted_Iic`](ConditionalKernelsPaper/WeightedProduct.lean#L25 "NakanoLattices.WeightedProduct.tilted_Iic")
- [`change_of_weight`](ConditionalKernelsPaper/WeightedProduct.lean#L84 "NakanoLattices.WeightedProduct.change_of_weight")
- [`x_factor`](ConditionalKernelsPaper/WeightedProduct.lean#L122 "NakanoLattices.WeightedProduct.x_factor")
- [`y_factor`](ConditionalKernelsPaper/WeightedProduct.lean#L138 "NakanoLattices.WeightedProduct.y_factor")
- [`exponent_range`](ConditionalKernelsPaper/WeightedModel.lean#L49 "NakanoLattices.WeightedProduct.exponent_range")
- [`anchor_modular`](ConditionalKernelsPaper/WeightedModel.lean#L69 "NakanoLattices.WeightedProduct.anchor_modular")
- [`anchor_full_support`](ConditionalKernelsPaper/WeightedModel.lean#L86 "NakanoLattices.WeightedProduct.anchor_full_support")
- [`ratio_event`](ConditionalKernelsPaper/WeightedModel.lean#L104 "NakanoLattices.WeightedProduct.ratio_event")
- [`ordinary_probabilities`](ConditionalKernelsPaper/WeightedModel.lean#L121 "NakanoLattices.WeightedProduct.ordinary_probabilities")
- [`models`](ConditionalKernelsPaper/WeightedModel.lean#L152 "NakanoLattices.WeightedProduct.models")
- [`exists_embedding`](ConditionalKernelsPaper/WeightedModel.lean#L169 "NakanoLattices.WeightedProduct.exists_embedding")
- [`exists_coordinates`](ConditionalKernelsPaper/WeightedModel.lean#L179 "NakanoLattices.WeightedProduct.exists_coordinates")
- [`coordinatesOfProduct`](ConditionalKernelsPaper/WeightedCoordinates.lean#L42 "NakanoLattices.WeightedProduct.coordinatesOfProduct")
- [`map`](ConditionalKernelsPaper/WeightedCoordinates.lean#L90 "NakanoLattices.WeightedProduct.Coordinates.map")
- [`singleton_algebra`](ConditionalKernelsPaper/WeightedCoordinates.lean#L114 "NakanoLattices.WeightedProduct.Coordinates.singleton_algebra")
- [`named_le_qx`](ConditionalKernelsPaper/WeightedCoordinates.lean#L124 "NakanoLattices.WeightedProduct.Coordinates.named_le_qx")
- [`x_probability`](ConditionalKernelsPaper/WeightedCoordinates.lean#L139 "NakanoLattices.WeightedProduct.Coordinates.x_probability")
- [`half_laws`](ConditionalKernelsPaper/WeightedCoordinates.lean#L154 "NakanoLattices.WeightedProduct.Coordinates.half_laws")
- [`extension_laws`](ConditionalKernelsPaper/WeightedCoordinates.lean#L164 "NakanoLattices.WeightedProduct.Coordinates.extension_laws")
- [`component_law_iff`](ConditionalKernelsPaper/WeightedLaws.lean#L117 "NakanoLattices.BooleanNakanoSpace.component_law_iff")
- [`component_active_event`](ConditionalKernelsPaper/WeightedLaws.lean#L206 "NakanoLattices.BooleanNakanoSpace.component_active_event")
- [`component_type_iff`](ConditionalKernelsPaper/WeightedTypes.lean#L59 "NakanoLattices.BooleanNakanoSpace.component_type_iff")
- [`component_nondividing_iff`](ConditionalKernelsPaper/WeightedTypes.lean#L129 "NakanoLattices.BooleanNakanoSpace.component_nondividing_iff")
- [`weighted_exponent_component`](ConditionalKernelsPaper/WeightedExample.lean#L68 "NakanoLattices.WeightedProduct.weighted_exponent_component")
- [`weighted_example_dividing`](ConditionalKernelsPaper/WeightedExample.lean#L133 "NakanoLattices.WeightedProduct.weighted_example_dividing")
- [`weighted_example_disjoint`](ConditionalKernelsPaper/WeightedExample.lean#L140 "NakanoLattices.WeightedProduct.weighted_example_disjoint")
- [`weighted_slices`](ConditionalKernelsPaper/WeightedExample.lean#L78 "NakanoLattices.WeightedProduct.weighted_slices")
- [`weighted_threshold_types`](ConditionalKernelsPaper/WeightedExample.lean#L91 "NakanoLattices.WeightedProduct.weighted_threshold_types")
- [`weighted_common_least_base`](ConditionalKernelsPaper/WeightedExample.lean#L102 "NakanoLattices.WeightedProduct.weighted_common_least_base")
- [`weighted_canonical_base`](ConditionalKernelsPaper/WeightedExample.lean#L112 "NakanoLattices.WeightedProduct.weighted_canonical_base")

### Two nonforking extensions in the two-element equality structure, Section 7, line 168

`subsec:stable-nonforking` in `sections/nondividing.tex#L44`

- [`equalityOnlySignature`](ConditionalKernelsPaper/FiniteEquality.lean#L36 "ConditionalKernelsNondividing.equalityOnlySignature")
- [`finiteEqualityStructure`](ConditionalKernelsPaper/FiniteEquality.lean#L47 "ConditionalKernelsNondividing.finiteEqualityStructure")
- [`equalityPoint_dist`](ConditionalKernelsPaper/FiniteEquality.lean#L32 "ConditionalKernelsNondividing.equalityPoint_dist")
- [`finiteEqualitySwap`](ConditionalKernelsPaper/FiniteEquality.lean#L79 "ConditionalKernelsNondividing.finiteEqualitySwap")
- [`finiteEquality_hasStableFormulas`](ConditionalKernelsPaper/FiniteEquality.lean#L113 "ConditionalKernelsNondividing.finiteEquality_hasStableFormulas")
- [`finiteEquality_emptyType_unique`](ConditionalKernelsPaper/FiniteEquality.lean#L171 "ConditionalKernelsNondividing.finiteEquality_emptyType_unique")
- [`finiteEqualityGlobalTypes_ne`](ConditionalKernelsPaper/FiniteEquality.lean#L200 "ConditionalKernelsNondividing.finiteEqualityGlobalTypes_ne")
- [`finiteEqualityGlobalTypes_exactly_two`](ConditionalKernelsPaper/FiniteEquality.lean#L206 "ConditionalKernelsNondividing.finiteEqualityGlobalTypes_exactly_two")
- [`finiteEqualityGlobalType_restrict_empty`](ConditionalKernelsPaper/FiniteEquality.lean#L214 "ConditionalKernelsNondividing.finiteEqualityGlobalType_restrict_empty")
- [`finiteEqualityGlobalType_swap`](ConditionalKernelsPaper/FiniteEquality.lean#L221 "ConditionalKernelsNondividing.finiteEqualityGlobalType_swap")
- [`finiteEqualityImaginaryPoint_mem_acl_empty`](ConditionalKernelsPaper/FiniteEquality.lean#L302 "ConditionalKernelsNondividing.finiteEqualityImaginaryPoint_mem_acl_empty")
- [`finiteEquality_nonforking_not_invariant`](ConditionalKernelsPaper/FiniteEquality.lean#L348 "ConditionalKernelsNondividing.finiteEquality_nonforking_not_invariant")

### Constant-exponent Bernoulli extension in Section 6, lines 10–26

`sec:extensions` in `sections/geometric_extensions.tex#L2`

- [`QuarterMasses`](ConditionalKernelsPaper/ConstantBernoulli.lean#L45 "NakanoLattices.BooleanNakanoSpace.QuarterMasses")
- [`exists_quarter_copy`](ConditionalKernelsPaper/ConstantBernoulli.lean#L55 "NakanoLattices.BooleanNakanoSpace.exists_quarter_copy")
- [`exists_constant_bernoulli_pair`](ConditionalKernelsPaper/ConstantBernoulli.lean#L63 "NakanoLattices.BooleanNakanoSpace.exists_constant_bernoulli_pair")
- [`constant_singleton_algebra`](ConditionalKernelsPaper/ConstantBernoulli.lean#L110 "NakanoLattices.BooleanNakanoSpace.constant_singleton_algebra")
- [`constant_bernoulli_atoms`](ConditionalKernelsPaper/ConstantBernoulli.lean#L141 "NakanoLattices.BooleanNakanoSpace.constant_bernoulli_atoms")
- [`half_iff_quarters`](ConditionalKernelsPaper/BernoulliPartition.lean#L102 "NakanoLattices.BernoulliPartition.half_iff_quarters")
- [`constant_probability_iff_quarters`](ConditionalKernelsPaper/ConstantBernoulli.lean#L174 "NakanoLattices.BooleanNakanoSpace.constant_probability_iff_quarters")
- [`constant_extension_iff_quarters`](ConditionalKernelsPaper/ConstantBernoulli.lean#L183 "NakanoLattices.BooleanNakanoSpace.constant_extension_iff_quarters")
- [`constant_bernoulli_laws`](ConditionalKernelsPaper/ConstantBernoulli.lean#L191 "NakanoLattices.BooleanNakanoSpace.constant_bernoulli_laws")
- [`constant_bernoulli_types`](ConditionalKernelsPaper/ConstantBernoulliSlices.lean#L47 "NakanoLattices.BooleanNakanoSpace.constant_bernoulli_types")

### Constant-exponent slices before and after naming u in Section 9, lines 128–145

`sec:canonical-bases` in `sections/canonical_bases.tex#L2`

- [`component_slice_at_anchor`](ConditionalKernelsPaper/WeightedTypes.lean#L98 "NakanoLattices.BooleanNakanoSpace.component_slice_at_anchor")
- [`component_slice_named_at`](ConditionalKernelsPaper/WeightedLaws.lean#L172 "NakanoLattices.BooleanNakanoSpace.component_slice_named_at")
- [`constant_bernoulli_slices`](ConditionalKernelsPaper/ConstantBernoulliSlices.lean#L66 "NakanoLattices.BooleanNakanoSpace.constant_bernoulli_slices")
- [`constant_bernoulli_supports`](ConditionalKernelsPaper/ConstantBernoulliSlices.lean#L84 "NakanoLattices.BooleanNakanoSpace.constant_bernoulli_supports")

### Moving thresholds over a fixed elementary submodel in Section 9, lines 390–413

`eq:canonical-interdefinability` in `sections/canonical_bases.tex#L383`

- [`paper_integrated_quantile`](ConditionalKernelsPaper/Thresholds.lean#L30 "NakanoLattices.paper_integrated_quantile")
- [`paper_indicator_quantile`](ConditionalKernelsPaper/Thresholds.lean#L77 "NakanoLattices.paper_indicator_quantile")
- [`paper_bernoulli_slice`](ConditionalKernelsPaper/Thresholds.lean#L108 "NakanoLattices.BooleanNakanoSpace.paper_bernoulli_slice")
- [`paper_slice_jump`](ConditionalKernelsPaper/Thresholds.lean#L139 "NakanoLattices.BooleanNakanoSpace.paper_slice_jump")
- [`paper_slice_discontinuous`](ConditionalKernelsPaper/Thresholds.lean#L222 "NakanoLattices.BooleanNakanoSpace.paper_slice_discontinuous")
- [`paper_uniform_probability`](ConditionalKernelsPaper/Columns.lean#L70 "NakanoLattices.NormalizedLebesgueProduct.paper_uniform_probability")
- [`paper_threshold_limit`](ConditionalKernelsPaper/Thresholds.lean#L177 "NakanoLattices.BooleanNakanoSpace.paper_threshold_limit")
- [`paper_slice_discontinuousWithin`](ConditionalKernelsPaper/Thresholds.lean#L196 "NakanoLattices.BooleanNakanoSpace.paper_slice_discontinuousWithin")
- [`qxInclusion`](ConditionalKernelsPaper/MovingBase.lean#L55 "NakanoLattices.WeightedProduct.qxInclusion")
- [`qx_modular`](ConditionalKernelsPaper/MovingBase.lean#L58 "NakanoLattices.WeightedProduct.qx_modular")
- [`marginal_models`](ConditionalKernelsPaper/MovingBase.lean#L67 "NakanoLattices.WeightedProduct.marginal_models")
- [`qxElementary`](ConditionalKernelsPaper/MovingBase.lean#L94 "NakanoLattices.WeightedProduct.qxElementary")
- [`qxModel`](ConditionalKernelsPaper/MovingBase.lean#L61 "NakanoLattices.WeightedProduct.qxModel")
- [`qx_elementary_range`](ConditionalKernelsPaper/MovingBase.lean#L101 "NakanoLattices.WeightedProduct.qx_elementary_range")
- [`mem_qxModel`](ConditionalKernelsPaper/MovingBase.lean#L112 "NakanoLattices.WeightedProduct.mem_qxModel")
- [`anchor_mem_qx`](ConditionalKernelsPaper/MovingBase.lean#L135 "NakanoLattices.WeightedProduct.anchor_mem_qx")
- [`qx_conditioning`](ConditionalKernelsPaper/MovingBase.lean#L151 "NakanoLattices.WeightedProduct.qx_conditioning")
- [`component_slice_of_mem`](ConditionalKernelsPaper/MovingSlices.lean#L25 "NakanoLattices.BooleanNakanoSpace.component_slice_of_mem")
- [`threshold`](ConditionalKernelsPaper/MovingSlices.lean#L80 "NakanoLattices.WeightedProduct.threshold")
- [`threshold_mono`](ConditionalKernelsPaper/MovingSlices.lean#L83 "NakanoLattices.WeightedProduct.threshold_mono")
- [`w`](ConditionalKernelsPaper/MovingSlices.lean#L89 "NakanoLattices.WeightedProduct.w")
- [`threshold_vector`](ConditionalKernelsPaper/MovingSlices.lean#L93 "NakanoLattices.WeightedProduct.threshold_vector")
- [`threshold_uniform`](ConditionalKernelsPaper/MovingSlices.lean#L107 "NakanoLattices.WeightedProduct.threshold_uniform")
- [`threshold_ratio`](ConditionalKernelsPaper/MovingSlices.lean#L119 "NakanoLattices.WeightedProduct.threshold_ratio")
- [`threshold_probability`](ConditionalKernelsPaper/MovingSlices.lean#L123 "NakanoLattices.WeightedProduct.threshold_probability")
- [`threshold_mass_zero`](ConditionalKernelsPaper/MovingSlices.lean#L128 "NakanoLattices.WeightedProduct.threshold_mass_zero")
- [`quantileValue`](ConditionalKernelsPaper/MovingSlices.lean#L146 "NakanoLattices.WeightedProduct.quantileValue")
- [`threshold_quantile`](ConditionalKernelsPaper/MovingSlices.lean#L149 "NakanoLattices.WeightedProduct.threshold_quantile")
- [`threshold_integral`](ConditionalKernelsPaper/MovingSlices.lean#L167 "NakanoLattices.WeightedProduct.threshold_integral")
- [`anchor_norm`](ConditionalKernelsPaper/MovingSlices.lean#L176 "NakanoLattices.WeightedProduct.anchor_norm")
- [`threshold_jump`](ConditionalKernelsPaper/MovingSlices.lean#L197 "NakanoLattices.WeightedProduct.threshold_jump")
- [`threshold_limit`](ConditionalKernelsPaper/MovingSlices.lean#L210 "NakanoLattices.WeightedProduct.threshold_limit")
- [`threshold_discontinuous`](ConditionalKernelsPaper/MovingSlices.lean#L216 "NakanoLattices.WeightedProduct.threshold_discontinuous")
- [`threshold_not_uniform`](ConditionalKernelsPaper/MovingSlices.lean#L224 "NakanoLattices.WeightedProduct.threshold_not_uniform")

### Identical slices and different types in Section 9, lines 415–422

`eq:slice-family` in `sections/canonical_bases.tex#L116`

- [`term_slices_of_same_projection`](ConditionalKernelsPaper/ZeroSlices.lean#L69 "NakanoLattices.BooleanNakanoSpace.term_slices_of_same_projection")
- [`fullTermSlice_eq_zero_of_zero_projection`](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L152 "NakanoLattices.BooleanNakanoSpace.fullTermSlice_eq_zero_of_zero_projection")
- [`sameType_over_base_iff_same_emptyType_of_zero_projections`](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L212 "NakanoLattices.BooleanNakanoSpace.sameType_over_base_iff_same_emptyType_of_zero_projections")
- [`globalNondividingExtension_invariantOver_empty_of_zero_projection`](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L239 "NakanoLattices.BooleanNakanoSpace.globalNondividingExtension_invariantOver_empty_of_zero_projection")
- [`zero_and_disjoint_slices`](ConditionalKernelsPaper/ZeroSlices.lean#L41 "NakanoLattices.BooleanNakanoSpace.zero_and_disjoint_slices")
- [`exists_disjoint_same_slices`](ConditionalKernelsPaper/ZeroSlices.lean#L120 "NakanoLattices.BooleanNakanoSpace.exists_disjoint_same_slices")

### Least real bases and the two-generator example at constant exponent in Section 9, lines 648–654

`subsec:exponent-bases` in `sections/canonical_bases.tex#L456`

- [`constant_exponent_law`](ConditionalKernelsPaper/ConstantBases.lean#L38 "NakanoLattices.BooleanNakanoSpace.constant_exponent_law")
- [`constant_singleton_closure`](ConditionalKernelsPaper/ConstantBases.lean#L70 "NakanoLattices.BooleanNakanoSpace.constant_singleton_closure")
- [`constant_closed_bases_iff`](ConditionalKernelsPaper/ConstantBases.lean#L99 "NakanoLattices.BooleanNakanoSpace.constant_closed_bases_iff")
- [`constant_least_real_base`](ConditionalKernelsPaper/ConstantBases.lean#L131 "NakanoLattices.BooleanNakanoSpace.constant_least_real_base")
- [`models`](ConditionalKernelsPaper/IntervalLp.lean#L37 "NakanoLattices.IntervalLp.models")
- [`lpEquiv`](ConditionalKernelsPaper/IntervalLp.lean#L97 "NakanoLattices.IntervalLp.lpEquiv")
- [`lpEquiv_abs`](ConditionalKernelsPaper/IntervalLp.lean#L111 "NakanoLattices.IntervalLp.lpEquiv_abs")
- [`lpEquiv_modular`](ConditionalKernelsPaper/IntervalLp.lean#L119 "NakanoLattices.IntervalLp.lpEquiv_modular")
- [`oneLp`](ConditionalKernelsPaper/IntervalLp.lean#L123 "NakanoLattices.IntervalLp.oneLp")
- [`timeLp`](ConditionalKernelsPaper/IntervalLp.lean#L124 "NakanoLattices.IntervalLp.timeLp")
- [`unit_scalar`](ConditionalKernelsPaper/IntervalLp.lean#L132 "NakanoLattices.IntervalLp.unit_scalar")
- [`time_scalar`](ConditionalKernelsPaper/IntervalLp.lean#L135 "NakanoLattices.IntervalLp.time_scalar")
- [`time_ratio`](ConditionalKernelsPaper/TwoGenerators.lean#L48 "NakanoLattices.IntervalLp.time_ratio")
- [`ratio_cuts_generate`](ConditionalKernelsPaper/TwoGenerators.lean#L57 "NakanoLattices.IntervalLp.ratio_cuts_generate")
- [`exists_embedding`](ConditionalKernelsPaper/TwoGenerators.lean#L79 "NakanoLattices.IntervalLp.exists_embedding")
- [`image_eq_definableClosure`](ConditionalKernelsPaper/TwoGenerators.lean#L105 "NakanoLattices.IntervalLp.image_eq_definableClosure")

### Models over localizable measure algebras in Appendix A.3

`subsec:algebra-models` in `sections/scalar_descent.tex#L138`

- [`paper_boolean_model`](ConditionalKernelsPaper/Model.lean#L31 "NakanoLattices.BooleanNakanoSpace.paper_boolean_model")
- [`originalBallStructure_models_orliczCore`](Library/NakanoLattices/Signatures/BooleanNakanoGuards.lean#L358 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_models_orliczCore")
- [`originalBallStructure_models_logConvexityTheory`](Library/NakanoLattices/Signatures/BooleanNakanoBalls.lean#L210 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_models_logConvexityTheory")
- [`originalBallStructure_models_partitionTheory`](Library/NakanoLattices/Signatures/BooleanNakanoPartition.lean#L203 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_models_partitionTheory")
- [`originalBallStructure_models_compactContainmentTheory`](Library/NakanoLattices/Signatures/BooleanNakanoRange.lean#L97 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_models_compactContainmentTheory")
- [`originalBallStructure_models_compactWindowTheory`](Library/NakanoLattices/Signatures/BooleanNakanoRange.lean#L171 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_models_compactWindowTheory")
- [`originalBallStructure_models_fragmentationTheory`](Library/NakanoLattices/Signatures/BooleanNakanoFragmentation.lean#L110 "NakanoLattices.BooleanNakanoSpace.originalBallStructure_models_fragmentationTheory")

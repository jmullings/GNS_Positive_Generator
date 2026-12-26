module

public import GNSGenerator.Definitions
public import GNSGenerator.CauchySchwarz
public import GNSGenerator.NullSpace
public import GNSGenerator.Quotient
public import GNSGenerator.DominatedForm
public import GNSGenerator.Completion
public import GNSGenerator.RieszOperator
public import GNSGenerator.FiniteDimensionalGenerator
public import GNSGenerator.InfiniteDimensionalGenerator
public import GNSGenerator.InfDimLogGeneratorDraft

/-!
# Palomar solution module
...
-/

attribute [-instance] instCommCStarAlgebraComplex

namespace GNS

@[expose] public section

/-- Gate 3.5-D2: existence of the logarithmic generator semigroup on an
infinite-dimensional Hilbert space. -/
theorem inf_dim_log_generator : InfDimLogGeneratorStatement :=
  inf_dim_log_generator_draft

end

end GNS

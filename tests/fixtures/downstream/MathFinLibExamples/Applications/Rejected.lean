module

public import MathFinLib

@[expose] public section

namespace ClientFixture

open LibraryFixture

private axiom localAssumption : True

private theorem helper : True := localAssumption

theorem partialProof : (0 + 0 = 0) ∧ False :=
  ⟨source 0, by sorry⟩

theorem throughLocalAxiom : (0 + 0 = 0) ∧ True :=
  ⟨source 0, helper⟩

theorem throughLibraryAxiom : (0 + 0 = 0) ∧ True :=
  ⟨source 0, fromUntrusted⟩

end ClientFixture

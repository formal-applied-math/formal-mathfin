module

public import MathFinLib

@[expose] public section

namespace ClientFixture

open LibraryFixture

private theorem helper (n : Nat) : n + 0 = n := source n

/-- This text mentions `LibraryFixture.internal`. -/
theorem throughHelper (n : Nat) : (n + 0 = n) ∧ True :=
  ⟨helper n, True.intro⟩

theorem throughAuxiliary (n : Nat) : True ∧ (n + 0 = n) := by
  refine ⟨True.intro, ?_⟩
  as_aux_lemma => exact source n

theorem copy (n : Nat) : n + 0 = n := source n

theorem domainOnly (_ : Tagged mark) : True := True.intro

theorem typeArgumentOnly : Tagged mark :=
  @id (Tagged mark) True.intro

theorem auxiliaryTypeOnly : True ∧ True :=
  ⟨by
    as_aux_lemma => exact @id (Tagged mark) True.intro, True.intro⟩

theorem unusedBinding (n : Nat) : True := by
  have _unused := source n
  exact True.intro

theorem bindingForTypeOnly : True := by
  let witness := mark
  exact @id (Tagged witness) True.intro

theorem typeAndValue (_ : Tagged mark) : (0 = 0) ∧ True :=
  ⟨mark, True.intro⟩

theorem withStandardAxiom (n : Nat) : Nonempty Nat ∧ n + 0 = n :=
  ⟨⟨Classical.choice (show Nonempty Nat from ⟨n⟩)⟩, source n⟩

end ClientFixture

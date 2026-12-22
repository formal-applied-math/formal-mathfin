module

@[expose] public section

namespace LibraryFixture

theorem internal (n : Nat) : n + 0 = n := rfl

theorem source (n : Nat) : n + 0 = n := internal n

theorem mark : 0 = 0 := rfl

def Tagged (_ : 0 = 0) : Prop := True

axiom untrusted : True

theorem fromUntrusted : True := untrusted

end LibraryFixture

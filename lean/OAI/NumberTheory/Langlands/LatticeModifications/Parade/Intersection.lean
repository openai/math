module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset

/-!
# Intersections of banks

Arbitrary finite palettes on two banks of an exchange.
Merge. Amortized arithmetically (`Hop`) to all further joint
expansions. Using `Fits.bank` and `Ideal.bank`, every pose
on each involved palette witnesses readiness, with `Admitted`
and arithmetic `Hop` criteria, hence Era authority.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
variable {q q' : l.Quake} {a b : Col → S.clock.Color} {m n : Col → Bool × S.clock.Color}
  {j : ℕ} {f g : Face}
  {s : Bool}

theorem Ideal.sound (I : Ideal q) : q.SoundWave := I.legal.neutral

theorem Ideal.bank (I : Ideal q) (s : Bool) : Ideal (q.bank s) where
  legal := ⟨I.sound.bank s, Or.inl rfl⟩
  divided := Or.inl rfl
  standard := I.standard

/-- Simultaneous Schedule constraint for joint comparisons.
Direction `f` (bank) → `g` (joint). -/
abbrev Leads {L : Type} {c : ClockData L} (s : Bool) (f : Face) (a : Col → c.Color)
    (g : Face) (m : Col → Bool × c.Color) :=
  Keeps f (flag s a) g m

theorem Palette.mixedBank (pa : Palette (q.bank s) j f a) :
    Mixed q j f (flag s a) :=
  ⟨pa.slots, pa.column⟩

theorem Palette.merge (pa : Palette (q.bank false) j f a)
    (pb : Palette (q.bank true) j g b) (dj : Disjoint f g) :
    ∃ m, Mixed q j (f ∪ g) m ∧ Leads false f a (f ∪ g) m ∧ Leads true g b (f ∪ g) m :=
  pa.mixedBank.splice pb.mixedBank (fun _ hf hg => (Finset.disjoint_left.mp dj hf hg).elim)

theorem Leads.cross (h : Leads s f a g m) (q : l.Quake) :
    Hop (.cross false s) (q.bank s) f (left a) q g m where
  subset := h.subset
  links := ⟨rfl, rfl, rfl, rfl⟩
  color i hi := by rw [← h.agree i hi]; exact ⟨rfl,rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Parade

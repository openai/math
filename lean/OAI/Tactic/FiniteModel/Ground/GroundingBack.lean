module

public import OAI.Tactic.FiniteModel.Ground.GroundingAtom
public import OAI.Tactic.FiniteModel.Ground.GroundingConclusion

/-!
# Matching backwards

Select one path of the disjunction whose leaf agrees with a given signed
SAT literal. This certifies that the disjunction follows from that literal.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low SIMD Tests

def Frame.withIdx (e : Frame) {w} (j : Col w) : Frame := ⟨e.base,w,j⟩

def Frame.drop (k : Nat) (e : Frame) : Frame :=
  ⟨⟨Col.drop k e.base.lot, _, Col.drop k e.base.arg⟩, _, Col.drop k e.idx⟩

def Allowed (n : Nat) (e : Frame) (w : Nat) (r : Range w) (pos : Col w) : Prop :=
  ∀ i, i < n → r.holds (e.env i) (pos i)

theorem allowedFull (n e w pos) : Allowed n e w .full pos :=
  fun _ _ => trivial

theorem allowedPair (n e w a b pos l u)
    (hl : Runs n e a l) (hu : Runs n e b u)
    (check : Col.All n (both (le l pos) (lt pos u))) :
    Allowed n e w (.pair a b) pos := by
  intro i hi
  have := check i hi
  rw [both_ok,le_ok,lt_ok,← hl i hi,← hu i hi] at this
  exact this

def BackAt (g : Setup) (inv : Bool) (e : Frame) (code : Col 32) (d : D) (i : Nat) : Prop :=
  ∀ z : World g, z.s.lot = (e.env i).lot →
    ∀ slot, signed inv (z.val slot (code i)) → d.denote z.x (e.env i) slot

def Back (g : Setup) (n : Nat) (inv : Bool) (e : Frame) (code : Col 32) (d : D) : Prop :=
  ∀ i, i < n → BackAt g inv e code d i

namespace Back
variable (g : Setup) (n : Nat) (inv : Bool) (e : Frame) (code : Col 32)

theorem lit (a) (h : Matches g n inv e yes code a) :
    Back g n inv e code (.lit a) := by
  intro i hi z hz slot p
  rw [D.denote]
  exact (h i hi rfl z hz slot).mp p

theorem left (a b) (h : Back g n inv e code a) :
    Back g n inv e code (.or a b) := by
  intro i hi z hz slot p
  rw [D.denote]
  exact Or.inl (h i hi z hz slot p)

theorem right (a b) (h : Back g n inv e code b) :
    Back g n inv e code (.or a b) := by
  intro i hi z hz slot p
  rw [D.denote]
  exact Or.inr (h i hi z hz slot p)

theorem guard (t : Word 1) (a v) (r : Runs n e t v)
    (h : Back g n inv e code a) (check : Col.All n v) :
    Back g n inv e code (.guard t a) := by
  intro i hi z hz slot p
  rw [D.denote]
  exact ⟨(r i hi).trans (check i hi), h i hi z hz slot p⟩

theorem loop (w r a pos) (hp : Allowed n e w r pos)
    (h : Back g n inv (e.withIdx pos) code a) :
    Back g n inv e code (.loop w r a) := by
  intro i hi z hz slot p
  rw [D.denote]
  exact ⟨pos i, hp i hi, h i hi z hz slot p⟩

theorem slice (d start)
    (h : Back g n inv (e.drop start) (Col.drop start code) d) :
    Run start n (BackAt g inv e code d) := h

theorem combine (d)
    (h : Run 0 n (BackAt g inv e code d)) :
    Back g n inv e code d := by
  intro i hi
  have := h i hi
  rw [Nat.zero_add] at this
  exact this

end Back
end OAI.Tactic.FiniteModel.Ground

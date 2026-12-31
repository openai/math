module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Native

/-!
# A change of panels may interchange orientations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r s : Reed A) {X : B.R.N}

def turn (p : Profile T.K) : Profile T.K :=
  if r.y = s.y then p else p.dual

theorem turn_self (p : Profile T.K) : r.turn r p = p := by simp [turn]

theorem turn_turn (p : Profile T.K) : s.turn r (r.turn s p) = p := by
  unfold turn
  simp only [eq_comm (a := s.y)]
  split
  · rfl
  · exact p.dual_dual

theorem turn_le {p f : Profile T.K} : r.turn s p ≤ r.turn s f ↔ p ≤ f := by
  unfold turn
  split
  · rfl
  · rw [Profile.dual_le_dual_iff]

theorem turn_sup (p f : Profile T.K) : r.turn s (p ⊔ f) = r.turn s p ⊔ r.turn s f := by
  unfold turn
  split
  · rfl
  · exact p.dual_sup f

theorem turn_native {q : LieQuotient T.K} {p} (hp : Native q p) :
    Native q (r.turn s p) := by
  unfold turn
  split
  · exact hp
  · exact hp.dual

def flip (m : Motif T X) : Motif T X := m.map (r.turn s) id

@[simp] theorem flip_red (p : Profile T.K) (x : (duo T).pred X) :
    r.flip s (.red p x) = .red (r.turn s p) x := rfl

@[simp] theorem flip_join (m n : Motif T X) :
    r.flip s (m.join n) = (r.flip s m).join (r.flip s n) := rfl

@[simp] theorem flip_meet (m n : Motif T X) :
    r.flip s (m.meet n) = (r.flip s m).meet (r.flip s n) := rfl

theorem flip_self (m : Motif T X) : r.flip r m = m := by
  induction m <;> simp [*,turn_self]

theorem flip_flip (m : Motif T X) : s.flip r (r.flip s m) = m := by
  induction m <;> simp [*,turn_turn]

theorem extent_flip (m : Motif T X) :
    (r.flip s m).extent = r.turn s m.extent := by
  induction m <;> simp [*,turn_sup]

theorem flip_map {Y} (m : Motif T X) (j : (duo T).pred X → (duo T).pred Y) :
    r.flip s (m.map id j) = (r.flip s m).map id j := by
  induction m <;> simp [*]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

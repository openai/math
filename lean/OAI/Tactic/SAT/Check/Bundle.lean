module

public import OAI.Tactic.SAT.Check.DB

/-! # Collections of reusable database blocks -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-- Wire format of `DB`, to define shared blocks independently of `Config`. -/
structure Block where
  size : Nat
  rows : Nat
  starts : Nat
  desc : Nat
  atoms : Nat

def Block.db (c : Config) (b : Block) : DB c :=
  ⟨b.size, b.rows, ⟨b.starts⟩, ⟨b.desc⟩, ⟨b.atoms⟩⟩

inductive Bundle where
  | empty
  | leaf (b : Block)
  | join (l r : Bundle)

namespace Bundle

def db (c : Config) : Bundle → DB c
  | .empty => .empty c
  | .leaf b => b.db c
  | .join l r => DB.cat (l.db c) (r.db c)

def checkShape : Bundle → Bool
  | .empty => true
  | .leaf b => Vec.checkSeg (⟨b.starts⟩ : Mask b.rows) b.size
  | .join l r => l.checkShape && r.checkShape

def Claim (c : Config) (k : W) (M : Model) : Bundle → Prop
  | .empty => True
  | .leaf b => (b.db c).Shape ∧ (b.db c).Valid k M
  | .join l r => l.Claim c k M ∧ r.Claim c k M

variable {c : Config} {k : W} {M : Model} {b : Bundle}

theorem of_claim (h : b.Claim c k M) :
    (b.db c).Shape ∧ (b.db c).Valid k M := by
  induction b with
  | empty => rw [db]; exact ⟨DB.shape_empty, DB.valid_empty⟩
  | leaf => rw [Claim] at h; rw [db]; exact h
  | join a b ha hb =>
    rw [Claim] at h
    obtain ⟨sa, va⟩ := ha h.1
    obtain ⟨sb, vb⟩ := hb h.2
    rw [db, DB.valid_cat sa sb]
    exact ⟨DB.shape_cat sa sb, va, vb⟩

theorem shape (c : Config) (h : b.checkShape) : (b.db c).Shape := by
  induction b with
  | empty => rw [db]; exact DB.shape_empty
  | leaf =>
    rw [checkShape] at h
    rw [db]
    exact Vec.of_checkSeg h
  | join a b ha hb =>
    rw [checkShape, Bool.and_eq_true] at h
    rw [db]
    exact DB.shape_cat (ha h.1) (hb h.2)

theorem claim_iff (h : b.checkShape) :
    b.Claim c k M ↔ (b.db c).Valid k M := by
  induction b with
  | empty => rw [Claim, db]; exact ⟨fun _ => DB.valid_empty, fun _ => trivial⟩
  | leaf =>
    have := shape c h
    rw [db] at this
    rw [Claim, db, and_iff_right this]
  | join a b ha hb =>
    rw [checkShape, Bool.and_eq_true] at h
    rw [Claim, db, DB.valid_cat (shape c h.1) (shape c h.2), ha h.1, hb h.2]

end Bundle

end OAI.Tactic.SAT.Check

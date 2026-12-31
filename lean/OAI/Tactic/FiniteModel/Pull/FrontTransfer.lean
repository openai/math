module

public import OAI.Tactic.FiniteModel.Pull.FrontMeaning

/-! Assemble the frontend transfer over a theory and its query. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Pull
open Low SIMD

variable (s : Stage) (x : Model s)

private theorem decode (α : Type) [Codec α] (arg off : Nat) :
    HasParam (α := α) arg off (Codec.decode (BitVec.ofNat _ (arg >>> off))) := by
  unfold HasParam piece
  rw [Codec.encode_decode]

section Rigidity

variable (arg : Nat) (g : Word 1)

def RigidAt (off : Nat) (p : Pred s) : Prop :=
  eval (mainEnv s arg) g = 1 → s.Rigid (p (arg >>> off))

theorem rigidDone (off : Nat) (f : Form s) (guard : Prop)
    (hg : eval (mainEnv s arg) g = 1 ↔ guard)
    (h : guard → s.Rigid f) :
    RigidAt s arg g off (done s f) :=
  fun hp => h (hg.mp hp)

theorem rigidParam (off : Nat) (α : Type) [Codec α] (p : α → Pred s)
    (h : ∀ a, HasParam arg off a → RigidAt s arg g (off + Codec.width α) (p a)) :
    RigidAt s arg g off (take s α p) := by
  have := h _ (decode α arg off)
  unfold RigidAt at *
  rw [Nat.shiftRight_add] at this
  exact this

theorem rigid (id : Nat) (p : Pred s)
    (hp : Pick s x id p) (h : ∀ b, RigidAt s b g 0 p) : rigidity id g s x := by
  show Rigid (x id) g
  unfold Pick at hp
  rw [hp]; exact h

end Rigidity

section Rule

variable (arg : Nat)

/-- Transfer a user-level conclusion formula (quantifier over slots included). -/
def Conc (f : Face) (d : D) (C : Prop) : Prop :=
  let e := mainEnv s arg
  C → f.ok x e (d.denote x e)

theorem plain (w : Bool) (d : D) (p : Form s)
    (h : Body s x (mainEnv s arg) d p) :
    Conc s x arg (.plain w) d (Quant w p) := by
  intro hq
  have he := funext fun i => propext (h i)
  change Quant w (d.denote x (mainEnv s arg))
  rw [he]; exact hq

def Bidi (a b : Form s) := ∀ i, a i ↔ b i

theorem head (a : Lit) (d : D) (p q : Form s)
    (ha : L s x (mainEnv s arg) a q) (h : Body s x (mainEnv s arg) d p) :
    Conc s x arg (.head a) d (Bidi s q p) := by
  intro hq i
  exact (ha i).trans ((hq i).trans (h i).symm)

variable (g : Word 1) (lo hi : Word 24) (f : Face) (d : D)
  (G C : Prop)
  (hg : eval (mainEnv s arg) g = 1 ↔ G)
  (hc : Conc s x arg f d C)

include hg hc in
theorem anytime (h : G → C) : Rule.Valid x ⟨g,lo,hi,f,d⟩ arg :=
  fun p _ => hc (h (hg.mp p))

include hg hc in
theorem during (a b : Ix)
    (hl : eval (mainEnv s arg) lo = a) (hr : eval (mainEnv s arg) hi = b)
    (h : G → s.In a b → C) :
    Rule.Valid x ⟨g,lo,hi,f,d⟩ arg := by
  subst a; subst b
  exact fun p q => hc (h (hg.mp p) q)

theorem param (r : Rule) (off : Nat) (α : Type) [Codec α]
    (h : ∀ a : α, HasParam arg off a → Rule.Valid x r arg) :
    Rule.Valid x r arg :=
  h _ (decode α arg off)

end Rule

theorem theory (a b : Theory) (ha : a s x) (hb : b s x) : join a b s x := ⟨ha,hb⟩

section Query

variable (n : Row) (lot : Word 32) (ix : Word 24) (keep : Word 1) (d : D)

def Connect (arg : Nat) (l : Lot) (k : Ix) (g : Prop) (target : Form s) : Prop :=
  g → s.lot = l → s.ix = k →
  Query.Valid x ⟨n.toNat,lot,ix,keep,d⟩ arg → ∀ i, target i

theorem connect (arg : Nat) (l : Lot) (k : Ix) (g : Prop) (target p : Form s)
    (hl : eval (rowEnv arg) lot = l)
    (hk : eval (rowEnv arg) ix = k)
    (hg : eval (rowEnv arg) keep = 1 ↔ g)
    (hd : Body s x (mainEnv s arg) d p)
    (hp : ∀ i, p i ↔ target i) :
    Connect s x n lot ix keep d arg l k g target := by
  intro h e u v i
  exact (hp i).mp ((hd i).mp (v (hg.mpr h) (e.trans hl.symm) (u.trans hk.symm) i))

theorem query
    (l : Row → Lot) (k : Row → Ix) (g : Row → Prop) (target : Row → Form s)
    (h : ∀ arg r, HasParam arg 0 r →
      Connect s x n lot ix keep d arg (l r) (k r) (g r) (target r))
    (t : Theory) (ht : t s x)
    (c : Claim t ⟨n.toNat,lot,ix,keep,d⟩) :
    s.Check n l k g target := by
  intro r hr a b e
  have hr' : HasParam r.toNat 0 r := by
    show BitVec.ofNat 32 r.toNat = r
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact h _ _ hr' a b e (c s x ht _ hr)

end Query

end OAI.Tactic.FiniteModel.Pull

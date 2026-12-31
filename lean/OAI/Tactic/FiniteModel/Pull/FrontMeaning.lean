module

public import OAI.Tactic.FiniteModel.Low.Theory

/-!
# Rules to transfer between shallow predicates and low theory

`take` decodes a field of predicate arguments. `Reach` relates this decoder
to word expressions, allowing proving that low literals (`L`) and disjunctions
(`Body`) denote the expected predicates directly. To prove rigidity over raw
arguments we instead progressively introduce parameters by decoding pieces.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Pull
open Low SIMD

abbrev Form (s : Stage) := s.Slot → Prop

variable (s : Stage)

def take (α : Type) [Codec α] (p : α → Pred s) : Pred s :=
  fun a => p (Codec.decode (BitVec.ofNat _ a)) (a >>> Codec.width α)

def done (p : Form s) : Pred s := fun _ => p

/-- Select predicate number by a decision tree over the leaves. -/
def leaf (p : Pred s) : Model s := fun _ => p

def node (k : Nat) (a b : Model s) : Model s :=
  fun i => cond (i < k) (a i) (b i)

def Pick (x : Model s) (id : Nat) (p : Pred s) : Prop := x id = p

theorem pick (p : Pred s) : p = p := rfl

def Reach (e : Env) (p : Pred s) (f : Form s) (w : Nat) (t : Word w) : Prop :=
  p (eval e t).toNat = f

theorem reachDone (e : Env) (f : Form s) : Reach s e (done s f) f 0 (.lit 0 0) := rfl

theorem reachTake (e : Env) (α : Type) [Codec α] (p : α → Pred s) (a : α)
    (f : Form s) (w : Nat) (t : Word w) (u : Word (Codec.width α))
    (hu : eval e u = Codec.encode a)
    (h : Reach s e (p a) f w t) :
    Reach s e (take s α p) f (w + Codec.width α) (.app t u) := by
  have ht : eval e (.app t u) = eval e t ++ Codec.encode a := by
    unfold eval at *
    rw [Tm.eval, hu]
  let x := eval e t
  let y := Codec.encode a
  have h1 : BitVec.ofNat _ (x ++ y).toNat = y := by
    exact BitVec.extractLsb'_append_eq_right (a := x) (b := y)
  have h2 : (x ++ y).toNat >>> Codec.width α = x.toNat := by
    rw [BitVec.toNat_append, Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
      Nat.shiftRight_eq_zero _ _ y.isLt, Nat.or_zero]
  unfold Reach
  rw [ht, take, h1, h2, Codec.decode_encode]
  exact h

variable (x : Model s) (e : Env)

/-- Literal correspondence. -/
def L (a : Lit) (p : Form s) : Prop := ∀ i, a.denote x e i ↔ p i

theorem litVal (id : Nat) (neg : Bool) (p : Pred s) (f : Form s) (w : Nat) (t : Word w)
    (hp : Pick s x id p) (h : Reach s e p f w t) :
    L s x e ⟨id,neg,w,t⟩ (fun i => signed neg (f i)) := by
  intro i
  unfold Pick Reach at *
  unfold Lit.denote
  dsimp only
  rw [hp,h]

/-- Disjunction correspondence. -/
def Body (d : D) (p : Form s) : Prop := ∀ i, d.denote x e i ↔ p i

theorem litBody (a : Lit) (p) (h : L s x e a p) :
    Body s x e (.lit a) p := by
  intro i; rw [D.denote]; exact h i

theorem orBody (a b : D) (p q)
    (ha : Body s x e a p) (hb : Body s x e b q) :
    Body s x e (.or a b) (fun i => p i ∨ q i) := by
  intro i; rw [D.denote, ha i, hb i]

theorem guardBody (g : Word 1) (a : D) (f : Prop) (p)
    (hg : eval e g = 1 ↔ f) (ha : Body s x e a p) :
    Body s x e (.guard g a) (fun i => f ∧ p i) := by
  intro i; rw [D.denote, hg, ha i]

private theorem idx (α : Type) [Codec α] (a : α) : HasIdx (Codec.encode a).toNat a := by
  unfold HasIdx; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem loopBody (α : Type) [Codec α] (d : D) (p : α → Form s)
    (h : ∀ a n, HasIdx n a → Body s x (e.withIdx n) d (p a)) :
    Body s x e (.loop (Codec.width α) .full d) (fun i => ∃ a, p a i) := by
  intro i
  rw [D.denote]
  constructor
  · rintro ⟨j,_,hj⟩
    have hh := idx α (Codec.decode j)
    rw [Codec.encode_decode] at hh
    exact ⟨_, (h _ _ hh i).mp hj⟩
  · rintro ⟨a,ha⟩
    exact ⟨_, trivial, (h a _ (idx α a) i).mpr ha⟩

theorem rangeBody (w : Nat) (lo hi : Word w) (d : D)
    (a b : BitVec w) (p : BitVec w → Form s)
    (hl : eval e lo = a) (hr : eval e hi = b)
    (h : ∀ j n, HasIdx n j → Body s x (e.withIdx n) d (p j)) :
    Body s x e (.loop w (.pair lo hi) d)
      (fun i => ExRange a b (fun j => p j i)) := by
  intro i
  rw [D.denote]
  constructor
  · rintro ⟨j,⟨jl,jr⟩,hj⟩
    rw [hl] at jl; rw [hr] at jr
    exact ⟨j, jl, jr, (h j _ (idx _ j) i).mp hj⟩
  · rintro ⟨j,jl,jr,hj⟩
    rw [← hl] at jl; rw [← hr] at jr
    exact ⟨j, ⟨jl,jr⟩, (h j _ (idx _ j) i).mpr hj⟩

end OAI.Tactic.FiniteModel.Pull

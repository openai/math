module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Asm

/-!
# Silk prover: nodes, orders and semiring operations
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

abbrev s_zero (F : Type*) [Field F] := (0 : Span F)
abbrev s_one (F : Type*) [Field F] := (1 : Span F)

variable (A B C : Span F)
abbrev s_add := A + B
abbrev s_mul := A * B
abbrev s_inf := A ⊓ B
abbrev s_div := A / B
abbrev s_top (F : Type*) [Field F] := (⊤ : Span F)
abbrev s_le := A ≤ B
abbrev s_mem (x : F) (A : Span F) := x ∈ A

lemma forward (h : M A 1 B) : A ≤ B := by unfold M at h; rwa [mul_one] at h
lemma backward (h : A ≤ B) : M A 1 B := by unfold M; rwa [mul_one]

lemma memForward (x : F) (A : Span F) (h : M ⌜x⌝ 1 A) : x ∈ A :=
  atom_le.mp (forward _ _ h)

lemma memBackward (x : F) (A : Span F) (h : x ∈ A) : M ⌜x⌝ 1 A :=
  backward _ _ (atom_le.mpr h)

lemma eqL : A = B → A ≤ B := le_of_eq
lemma eqR : A = B → B ≤ A := ge_of_eq

lemma ident : A ≤ A := le_rfl
lemma addLeft : A ≤ A + B := le_sup_left
lemma addRight : B ≤ A + B := le_sup_right
lemma infLeft : A ⊓ B ≤ A := inf_le_left
lemma infRight : A ⊓ B ≤ B := inf_le_right
lemma divMul : M (A / B) B A := Span.le_div.mp le_rfl
lemma bound : A ≤ ⊤ := le_top
end

meta section
open Lean

def start : Asm Unit := do
  discard <| node (← app ``s_zero #[])
  discard <| node (← app ``s_one #[])

def getNode (i : Nat) : Asm Node := return ⟨i,(← get).layout.nodes[i]!⟩
def s0 : Asm Node := getNode 0
def s1 : Asm Node := getNode 1

def addRule (k d e : Node) (pr : Expr) : Asm Unit :=
  modifyRules fun s => { s with join := s.join.push ⟨k.i,d.i,e.i,pr⟩ }

def mulRule (k d e : Node) (pr : Expr) : Asm Unit :=
  modifyRules fun s => { s with prod := s.prod.push ⟨k.i,d.i,e.i,pr⟩ }

def diagRule (k d : Node) (pr : Expr) : Asm Unit :=
  modifyRules fun s => { s with diag := s.diag.push ⟨k.i,d.i,0,pr⟩ }

def le (a b : Node) : Asm Wire := do
  let p := #[a.val,b.val]
  return (← triple a (← s1) b).cast (← app ``s_le p)
    (mkApp (← app ``forward p)) (mkApp (← app ``backward p))

def mem (x : El) (a : Node) : Asm Wire := do
  let p := #[x.val,a.val]
  return (← triple x.atom (← s1) a).cast (← app ``s_mem p)
    (mkApp (← app ``memForward p)) (mkApp (← app ``memBackward p))

def edge (a b : Node) (pr : Expr) : Asm Unit := do
  Weave.assert (← le a b) pr

def equate (a b : Node) (pr : Expr) : Asm Unit := do
  let p := #[a.val,b.val,pr]
  edge a b (← app ``eqL p)
  edge b a (← app ``eqR p)

/-- Declare k = d * e. -/
def asProd (k d e : Node) (pr : Expr) : Asm Unit := do
  let p := #[k.val,← app ``s_mul #[d.val,e.val],pr]
  mulRule k d e (← app ``eqL p)
  Weave.assert (← triple d e k) (← app ``eqR p)

def sAdd (a b : Node) : Asm Node := do
  let p := #[a.val,b.val]
  node (← app ``s_add p) fun k => do
    edge a k (← app ``addLeft p)
    edge b k (← app ``addRight p)
    addRule k a b (← app ``ident #[k.val])

def sMul (a b : Node) : Asm Node := do
  node (← app ``s_mul #[a.val,b.val]) fun k => do
    let h ← app ``ident #[k.val]
    mulRule k a b h
    Weave.assert (← triple a b k) h

def sInf (a b : Node) : Asm Node := do
  let p := #[a.val,b.val]
  node (← app ``s_inf p) fun k => do
    edge k a (← app ``infLeft p)
    edge k b (← app ``infRight p)
    let h ← app ``ident #[k.val]
    modifyRules fun s => { s with meet := s.meet.push ⟨k.i,a.i,b.i,h⟩ }

def sDiv (a b : Node) : Asm Node := do
  let p := #[a.val,b.val]
  node (← app ``s_div p) fun k => do
    Weave.assert (← triple k b a) (← app ``divMul p)
    let h ← app ``ident #[k.val]
    modifyRules fun s => { s with div := s.div.push ⟨k.i,b.i,a.i,h⟩ }

def sTop : Asm Node := do
  node (← app ``s_top #[]) fun k => modifyQueue fun s => { s with top := k }

def finishTop : Asm Unit := do
  if let some t := (← get).layout.queue.top then
    let tt ← app ``s_mul #[t.val,t.val]
    Weave.assert (← triple t t t) (← app ``bound #[tt])
    for i in [1:(← get).layout.nodes.size] do
      let a ← getNode i
      edge a t (← app ``bound #[a.val])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave

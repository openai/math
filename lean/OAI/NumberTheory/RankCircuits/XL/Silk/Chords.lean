module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Gates

/-!
# Silk prover: difference triangles
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F]
variable (a b c d : F)

lemma diffAdd : (a-c) + (b-d) = (a+b) - (c+d) :=
  (add_sub_add_comm a b c d).symm

lemma diffSub : ((a-b)-(c-d)) + (b-d) = a-c := by
  rw [sub_sub_sub_comm, sub_add_cancel]

lemma diffMul : a * (b-d) + (a-c) * d = a*b - c*d := by
  rw [mul_sub, sub_mul, ← add_sub_assoc, sub_add_cancel]

lemma diffPow (n : ℕ) :
    ⌜a^n - b^n⌝ ≤ ⌜a-b⌝ * (⌜a⌝ + ⌜b⌝)^n.pred := by
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self,atom_zero]; exact bot_le
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; simp
    rw [pow_succ,pow_succ,Nat.pred_succ]
    refine le_trans (triangleZ _ _ _ (diffMul ..)) (sup_le ?_ ?_)
    · rw [atom_mul, atom_pow, mul_comm]
      exact mul_le_mul_right (pow_le_pow_left₀ bot_le le_sup_left n) _
    · rw [atom_mul]
      apply le_trans (mul_le_mul_left ih _)
      rw [mul_assoc]
      apply mul_le_mul_right
      conv_rhs => arg 2; rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)]
      rw [pow_succ]
      exact mul_le_mul_right le_sup_right _

lemma chord0 : ⌜a-b⌝ = ⌜a-b⌝ := rfl
lemma chord1 : ⌜a-(a-b)⌝ = ⌜b⌝ := by rw [sub_sub_cancel]
lemma chord2 : ⌜(a+b)-b⌝ = ⌜a⌝ := by rw [add_sub_cancel_right]
lemma chord3 : ⌜(a+b)-a⌝ = ⌜b⌝ := by rw [add_sub_cancel_left]

variable (x y z : F) (A B C : Span F)

lemma chordFlip (h : ⌜x-y⌝ = A) : ⌜y-x⌝ = A := by
  rw [← neg_sub, negEq, h]

lemma chordLoop (h : ⌜x-x⌝ = A) : A ≤ 0 := by
  rw [← h, sub_self, atom_zero]

lemma chordSame (h : ⌜x-y⌝ = A) (g : ⌜x-y⌝ = B) : A = B := h.symm.trans g

lemma chordThird (h : ⌜x-y⌝ = A) (g : ⌜y-z⌝ = B) (k : ⌜x-z⌝ = C) :
    C ≤ A + B := by
  rw [← h, ← g, ← k]
  exact triangleZ _ _ _ (sub_add_sub_cancel ..)

end

meta section
open Lean

abbrev Forms := Std.HashMap Nat Form

partial def descend (forms : Forms) (x y : El) (seen : Std.HashSet Nat) :
    Asm (El × Std.HashSet Nat) := do
  let z ← eSub x y
  if x.atom.i == y.atom.i || seen.contains z.atom.i then return (z, seen)
  let seen := seen.insert z.atom.i
  let some f := forms[x.atom.i]? | return (z,seen)
  let some g := forms[y.atom.i]? | return (z,seen)
  match f, g with
  | .add a b, .add c d =>
    let (u,seen) ← descend forms a c seen
    let (v,seen) ← descend forms b d seen
    triangle u v z (← app ``diffAdd #[a.val,b.val,c.val,d.val])
    return (z,seen)
  | .sub a b, .sub c d =>
    let (u,seen) ← descend forms a c seen
    let (v,seen) ← descend forms b d seen
    triangle z v u (← app ``diffSub #[a.val,b.val,c.val,d.val])
    return (z,seen)
  | .mul a b, .mul c d =>
    let (u,seen) ← descend forms a c seen
    let (v,seen) ← descend forms b d seen
    triangle (← eMul a v) (← eMul u d) z (← app ``diffMul #[a.val,b.val,c.val,d.val])
    return (z,seen)
  | .pow a n, .pow b m =>
    if n != m then return (z,seen)
    let (u,seen) ← descend forms a b seen
    let v ← sPow (← sAdd a.atom b.atom) (mkApp (mkConst ``Nat.pred) n)
    mulRule z.atom u.atom v (← app ``diffPow #[a.val,b.val,n])
    return (z,seen)
  | _,_ => return (z,seen)

def differences : Asm Unit := do
  let forms := (← get).layout.queue.forms
  let fs := forms.foldl (init := ({} : Forms)) fun s (e,f) => s.insert e.atom.i f
  let mut seen := {}
  for (_,f) in forms do
    if let .sub x y := f then
      seen := (← descend fs x y seen).2

structure Chord where
  x : El
  y : El
  a : Node
  pr : Expr
deriving Inhabited

abbrev Graph := Std.HashMap Nat (Std.HashMap Nat Chord)

def link (g : Graph) (x y t : El) (pr : Expr) : Asm Graph := do
  let i := x.atom.i
  let j := y.atom.i
  let a := t.atom
  if i == j then
    edge a (← s0) (← app ``chordLoop #[x.val,a.val,pr])
    return g
  let row := g.getD i {}
  if let some old := row[j]? then
    if old.a.i != a.i then
      equate a old.a (← app ``chordSame #[x.val,y.val,a.val,old.a.val,pr,old.pr])
    return g
  let g := g.insert i (row.insert j ⟨x,y,a,pr⟩)
  let pr' ← app ``chordFlip #[x.val,y.val,a.val,pr]
  return g.insert j ((g.getD j {}).insert i ⟨y,x,a,pr'⟩)

def third (a b c : Chord) : Asm Unit := do
  addRule c.a a.a b.a (← app ``chordThird
    #[a.x.val,a.y.val,b.y.val,a.a.val,b.a.val,c.a.val,a.pr,b.pr,c.pr])

/-- Min-degree elimination triangulation. Limit the fill to avoid
materializing too many extra nodes. -/
def triangulate (graph : Graph) : Asm Unit := do
  let mut g := graph
  for _ in [:graph.size] do
    let mut i := 0
    let mut best := graph.size
    for (j,row) in g do
      if row.size < best then
        best := row.size
        i := j
    let row := g[i]!
    for (j,u) in row do
      for (k,v) in row do
        if j ≥ k then continue
        if !(g[j]!.contains k) then
          if best > 4 then continue
          let t ← eSub u.y v.y
          g ← link g u.y v.y t (← app ``chord0 #[u.y.val,v.y.val])
        let w := g[j]![k]!
        -- u:i,j  v:i,k w:j,k
        third u w v
        third g[j]![i]! v w
        third v g[k]![j]! u
    g := g.erase i
    for (j,_) in row do
      g := g.insert j (g[j]!.erase i)

def chords : Asm Unit := do
  let mut g := {}
  for (v,f) in (← get).layout.queue.forms do
    match f with
    | .sub x y =>
      g ← link g x y v (← app ``chord0 #[x.val,y.val])
      g ← link g x v y (← app ``chord1 #[x.val,y.val])
    | .add x y =>
      g ← link g v y x (← app ``chord2 #[x.val,y.val])
      g ← link g v x y (← app ``chord3 #[x.val,y.val])
    | _ => pure ()
  triangulate g

def finish (congr : Bool) : Asm Unit := do
  if congr then differences
  chords
  finishTop
  finishDomain
  finishPowers
  finishPackages

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave

module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Pins

/-!
# Silk prover: local ring predicates
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F] (R P A B : Span F)

lemma prime_mul (h : PrimeAt R P) (ha : A ≤ R) (hb : B ≤ R) (e : M A B P)
    (hna : ¬ A ≤ P) : B ≤ P := by
  intro y hy
  by_contra n
  exact hna fun x hx =>
    (h.prime (ha hx) (hb hy) (Span.mul_le.mp e hx hy)).resolve_right n

lemma prime_pow (n : ℕ) (h : PrimeAt R P) (ha : A ≤ R) (e : A ^ n ≤ P) : A ≤ P := by
  intro x hx
  have hx' : x ^ n ∈ P := e (atom_le.mp (by
    rw [atom_pow]
    exact pow_le_pow_left₀ bot_le (atom_le.mpr hx) n))
  clear e
  induction n with
  | zero =>
    rw [pow_zero] at hx'
    exact (h.proper (Span.one_le.mpr hx')).elim
  | succ n ih =>
    rw [pow_succ] at hx'
    exact (h.prime (h.box.pow_mem (ha hx) n) (ha hx) hx').elim ih id

lemma local_inv (x : F) (h : Local R P) (hx : x ∈ R) (n : x ∉ P) : x⁻¹ ∈ R :=
  h.inv hx n

lemma safe_inv (x : F) (h : Safe R) (hx : x ∈ R) : x⁻¹ ∈ R := h.inv hx

lemma local_inv' (x : F) (h : Local R P) (hx : x⁻¹ ∈ R) (n : x⁻¹ ∉ P) : x ∈ R := by
  simpa only [inv_inv] using h.inv hx n

lemma safe_inv' (x : F) (h : Safe R) (hx : x⁻¹ ∈ R) : x ∈ R := by
  simpa only [inv_inv] using h.inv hx

end

meta section
open Lean

def fields (w : Wire) (name : Name) (ws : Array Wire)
    (ctor : Option Expr := none) : Asm Unit := do
  for h : i in [:ws.size] do
    project w ws[i] i name
  if let some c := ctor then infer ws w c

def over (r m : Node) : Asm Wire := triple r m m

def box (r : Node) : Asm Wire := do
  prop (← app ``Box #[r.val]) fun w => do
    fields w ``Box #[← le (← s1) r, ← over r r] (← app ``Box.mk #[r.val])

def pocket (r m : Node) : Asm Wire := do
  let p := #[r.val,m.val]
  prop (← app ``Pocket p) fun w => do
    fields w ``Pocket #[← over r m, ← le m r] (← app ``Pocket.mk p)

def unit (r : Node) (x : El) : Asm Wire := do
  let p := #[r.val,x.val]
  prop (← app ``UnitAt p) fun w => do
    fields w ``UnitAt #[(← vanishes x).neg, ← mem x r, ← mem (← eInv x) r]
      (← app ``UnitAt.mk p)

def prime (r m : Node) : Asm Wire := do
  prop (← app ``PrimeAt #[r.val,m.val]) fun w => do
    fields w ``PrimeAt #[← box r, ← pocket r m, (← le (← s1) m).neg]
    modifyQueue fun q => { q with roots := q.roots.push (r,m,w) }

def localAt (r m : Node) : Asm Wire := do
  let p := #[r.val,m.val]
  prop (← app ``Local p) fun w => do
    infer #[w] (← prime r m) (← app ``Local.prime p)
    modifyQueue fun q => { q with locals := q.locals.push (r,m,w) }

def safe (r : Node) : Asm Wire := do
  prop (← app ``Safe #[r.val]) fun w => do
    fields w ``Safe #[← box r]
    modifyQueue fun q => { q with safes := q.safes.push (r,w) }

def maxAt (r m : Node) : Asm Wire := do
  prop (← app ``MaxAt #[r.val,m.val]) fun w => do
    fields w ``MaxAt #[← box r, ← pocket r m, (← le (← s1) m).neg]

def noeth (r m : Node) : Asm Wire := do
  prop (← app ``Noeth #[r.val,m.val]) fun w => do
    fields w ``Noeth #[← over r m]

def sField (k : Expr) : Asm Node := do
  node (← app ``subfield #[k]) fun a => do
    Weave.assert (← safe a) (← app ``safe_subfield #[k])

def finishPackages : Asm Unit := do
  -- Save queue pieces (don't keep the whole state alive)
  let q := (← get).layout.queue
  let products := (← get).layout.rules.prod
  for (r,m,w) in q.roots do
    for e in products do
      let a ← getNode e.d
      let b ← getNode e.e
      infer #[w, ← le a r, ← le b r, ← triple a b m, (← le a m).neg]
        (← le b m) (← app ``prime_mul #[r.val,m.val,a.val,b.val])
    for (a,n,b) in q.powers do
      infer #[w, ← le a r, ← le b m] (← le a m)
        (← app ``prime_pow #[r.val,m.val,a.val,n])
  for (x,y) in q.inverses do
    for (r,w) in q.safes do
      let a ← mem x r
      let b ← mem y r
      infer #[w,a] b (← app ``safe_inv #[r.val,x.val])
      infer #[w,b] a (← app ``safe_inv' #[r.val,x.val])
    for (r,m,w) in q.locals do
      let a ← mem x r
      let b ← mem y r
      let p := #[r.val,m.val,x.val]
      infer #[w,a,(← mem x m).neg] b (← app ``local_inv p)
      infer #[w,b,(← mem y m).neg] a (← app ``local_inv' p)

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave

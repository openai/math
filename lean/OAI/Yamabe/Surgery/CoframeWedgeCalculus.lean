module

public import OAI.Yamabe.Surgery.CoframeWedgeIdentities
public import Mathlib.Tactic.Ring

namespace OAI

/-! # Tactics for exterior algebra

`blade` proves identities in the free graded-commutative algebra
on atomic real forms (of concrete degrees), with coefficient
expressions in ℝ handled by `ring`.

`blade_coeffs` stops before the scalar goals.

Examples:

```lean
example (a b : Alternating E ℂ 1) :
    complexArea a ⋏ᵣ complexArea b =
      (1/2 : ℝ) • (rePart (a ⋏ᵢ b) ⋏ᵣ rePart (a ⋏ᵢ b)) := by blade

example (a b : Alternating E ℂ 1) {t : ℝ} (ht : t ≠ 0) :
    (t • a) ⋏ᵢ (t⁻¹ • b) = a ⋏ᵢ b := by
  blade_coeffs <;> field_simp <;> ring
```

* Goals are equalities of real or complex form expressions.
* Recognizes `+ - 0`, scalar multiplication by real or complex expressions,
  wedge (`⋏ᵣ`, `⋏ᵢ`), `Alternating.of0`, `Alternating.castDegree`, `rePart`, `imPart`, `complex`,
  `conjPart`, `complexPair`, `complexArea`. Also expands re/im of complex scalar
  expression + - * 0 1 I conj, division by numerals (not general
  inverse/division or powers). Other subexpressions can be treated as atoms.
* Make sure all operations are visible (not hidden by reducible wrappers
  or definitions). Atoms compared by definitional equality
  (reducible + instances).

The preprocessing simp also simplifies some scalar expressions inside
atoms. Before calling the tactic, rewrite
pullbacks (and any `Alternating.of1` algebra) as needed.

Uses custom Lean tactic code building proof terms over
an API for sparse Horner normal forms. It does not use reflection in
the kernel; proof size can be large on dense high-degree examples.
-/

/-! # Horner certificates for the blade tactic

Sparse normal forms are either zero (`z`), forms of degree
zero (`sc`), or sums `a ⋏ᵣ p + r` for an atom `a` of positive
degree and normal forms `p`, `r` (`hor`). Atoms in `p` must be
≥ a, strictly if a has odd degree. Atoms in `r` must be > a.
-/

public section
noncomputable section
namespace Yamabe.Surgery.WedgeIdentities

open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "A" => Alternating E ℝ

@[expose] def z (i : ℕ) : A i := 0
@[expose] def sc (x : ℝ) : A 0 := Alternating.of0 x
@[expose] def hor (i j : ℕ) (a : A i) (p : A j) (r : A (i+j)) : A (i+j) :=
  a ⋏ᵣ p + r

@[expose] def coef (a : A 0) : ℝ := a.to0
@[expose] def sgn (i j : ℕ) : ℝ := (-1:ℝ) ^ (i*j)

/-! ## Normalizing subexpressions -/

lemma doneZ (i : ℕ) : 0 = z (E := E) i := rfl

lemma doneSc (x : ℝ) : Alternating.of0 x = sc (E := E) x := rfl

lemma atSc (a : A 0) : a = sc (coef a) := by simp [sc, coef]

lemma atAtom (i : ℕ) (a : A i) : a = hor i 0 a (sc 1) (z i) := by
  simp [hor, sc, z, Alternating.scalarWedge_deg0_right]

lemma normAdd (i : ℕ) (a b p q t : A i)
    (ha : a = p) (hb : b = q) (h : p + q = t) : a + b = t := ha ▸ hb ▸ h

lemma normNeg (i : ℕ) (a p t : A i)
    (ha : a = p) (h : (-1:ℝ) • p = t) : -a = t := by
  rw [ha, ← h, neg_one_smul]

lemma normSub (i : ℕ) (a b p q u t : A i)
    (ha : a = p) (hb : b = q) (hu : (-1:ℝ) • q = u) (ht : p + u = t) :
    a - b = t := by
  rw [ha, hb, ← ht, ← hu, neg_one_smul, sub_eq_add_neg]

lemma normSmul (i : ℕ) (c : ℝ) (a p t : A i)
    (ha : a = p) (h : c • p = t) : c • a = t := ha ▸ h

lemma normWedge (i j : ℕ) (a : A i) (b : A j) (p : A i) (q : A j) (t : A (i+j))
    (ha : a = p) (hb : b = q) (h : p ⋏ᵣ q = t) : a ⋏ᵣ b = t := ha ▸ hb ▸ h

/-! ## Addition -/

lemma addZL (i : ℕ) (q : A i) : z i + q = q := zero_add q

lemma addZR (i : ℕ) (p : A i) : p + z i = p := add_zero p

lemma addSc (x y : ℝ) : sc x + sc y = sc (E := E) (x+y) := rfl

lemma addSame (i j : ℕ) (a : A i) (p : A j) (r : A (i+j)) (q : A j) (s : A (i+j))
    (u : A j) (v : A (i+j)) (hu : p + q = u) (hv : r + s = v) :
    hor i j a p r + hor i j a q s = hor i j a u v := by
  rw [← hu, ← hv, hor, hor, hor, Alternating.scalarWedge_add_right, add_add_add_comm]

lemma addLT (i j : ℕ) (a : A i) (p : A j) (r q v : A (i+j)) (hv : r + q = v) :
    hor i j a p r + q = hor i j a p v := by
  rw [hor, hor, add_assoc, hv]

lemma addGT (i j : ℕ) (a : A i) (p : A j) (r q v : A (i+j)) (hv : q + r = v) :
    q + hor i j a p r = hor i j a p v := by
  rw [hor, hor, add_left_comm, hv]

/-! ## Scaling -/

lemma smulZ (i : ℕ) (c : ℝ) : c • z i = z (E := E) i := smul_zero c

lemma smulSc (c x : ℝ) : c • sc x = sc (E := E) (c*x) := rfl

lemma smulHor (i j : ℕ) (c : ℝ) (a : A i) (p : A j) (r : A (i+j)) (u : A j) (v : A (i+j))
    (hu : c • p = u) (hv : c • r = v) :
    c • hor i j a p r = hor i j a u v := by
  rw [← hu, ← hv, hor, hor, smul_add, Alternating.scalarWedge_smul_right]

/-! ## Wedge product -/

private lemma reassoc {i j k : ℕ} (a : A i) (b : A j) (c : A k) :
    a ⋏ᵣ (b ⋏ᵣ c) = Alternating.castDegree (add_assoc ..) ((a ⋏ᵣ b) ⋏ᵣ c) := by
  rw [Alternating.scalarWedge_assoc a b c, Alternating.castDegree_castDegree]
  rfl

private lemma cross {i j k : ℕ} (a : A i) (b : A j) (c : A k) :
    Alternating.castDegree (add_left_comm i j k) (a ⋏ᵣ (b ⋏ᵣ c)) =
      b ⋏ᵣ (sgn i j • (a ⋏ᵣ c)) := by
  rw [reassoc, Alternating.castDegree_castDegree, Alternating.scalarWedge_comm a b, Alternating.scalarWedge_smul_left,
    Alternating.scalarWedge_castDegree_left, Alternating.castDegree_smul, Alternating.castDegree_castDegree, Alternating.scalarWedge_assoc b a c,
    Alternating.castDegree_castDegree, Alternating.scalarWedge_smul_right]
  rfl

lemma wedgeZL (i j : ℕ) (q : A j) : z i ⋏ᵣ q = z (i+j) := by simp [z]

lemma wedgeZR (i j : ℕ) (p : A i) : p ⋏ᵣ z j = z (i+j) := by simp [z]

lemma wedgeScL (j : ℕ) (c : ℝ) (q u : A j) (hu : c • q = u) :
    Alternating.castDegree (zero_add _) (sc c ⋏ᵣ q) = u := by
  rw [Alternating.scalarWedge_deg0_left, Alternating.castDegree_castDegree]
  simpa [sc]

lemma wedgeScR (i : ℕ) (c : ℝ) (p u : A i) (hu : c • p = u) :
    p ⋏ᵣ sc c = u := by simpa [sc, Alternating.scalarWedge_deg0_right]

lemma wedgeHor (i j k : ℕ) (a : A i) (p : A j) (r : A (i+j)) (q : A k)
    (u : A (j+k)) (v : A (i+j+k)) (w : A (i+(j+k))) (t : A (i+j+k))
    (hu : p ⋏ᵣ q = u) (hv : r ⋏ᵣ q = v)
    (hw : a ⋏ᵣ u = w) (ht : Alternating.castDegree (add_assoc ..).symm w + v = t) :
    hor i j a p r ⋏ᵣ q = t := by
  rw [hor, Alternating.scalarWedge_add_left, Alternating.scalarWedge_assoc, hu, hv, hw, ht]

/-! ## Left wedge by a single atom -/

lemma insertFirst (i j : ℕ) (a : A i) (q : A j) :
    a ⋏ᵣ q = hor i j a q (z (i+j)) := (add_zero _).symm

lemma insertSameOdd (m j : ℕ) (a : A (2*m+1)) (p : A j) (r : A (2*m+1+j))
    (u : A (2*m+1+(2*m+1+j))) (hu : a ⋏ᵣ r = u) :
    a ⋏ᵣ hor _ _ a p r = u := by
  rw [hor, Alternating.scalarWedge_add_right, reassoc, Alternating.scalarWedge_self_odd a ⟨m,rfl⟩, Alternating.scalarWedge_zero_left,
      Alternating.castDegree_zero, zero_add, hu]

lemma insertLater (i j k : ℕ) (a : A i) (b : A j) (p : A k) (r : A (j+k))
    (u : A (i+k)) (v : A (i+(j+k))) (w : A (i+k))
    (t : A (j+(i+k)))
    (hu : a ⋏ᵣ p = u) (hv : a ⋏ᵣ r = v)
    (hw : sgn i j • u = w)
    (ht : hor _ _ b w (Alternating.castDegree (add_left_comm i j k) v) = t) :
    Alternating.castDegree (add_left_comm i j k) (a ⋏ᵣ hor _ _ b p r) = t := by
  rw [hor, Alternating.scalarWedge_add_right, Alternating.castDegree_add, cross, hu, hv, hw]
  exact ht

lemma prune (i j : ℕ) (a : A i) (r : A (i+j)) : hor i j a (z j) r = r := by simp [hor,z]

lemma same (i : ℕ) (a : A i) : a = a := rfl

/-! ## Closing -/

lemma closeHor (i j : ℕ) (a : A i) (p : A j) (r : A (i+j)) (hp : p = 0) (hr : r = 0) :
    hor i j a p r = 0 := by rw [hp, hr]; exact prune i j a _

lemma closeZ (i : ℕ) : z (E := E) i = 0 := rfl

lemma closeSc (c : ℝ) (hc : c = 0) : sc (E := E) c = 0 := by subst c; rfl

lemma finish (i : ℕ) (a t : A i) (ha : a = t) (ht : t = 0) : a = 0 := ha.trans ht

end Yamabe.Surgery.WedgeIdentities
end
end

/-! # Horner normalization of real wedge products

Implementation of the blade tactic. Metaprogramming: builds
proof terms using the lemmas of Horner. The normalizer has
recursive meta definitions.
-/

public meta section
namespace Yamabe.Surgery.WedgeIdentities.Tactic
open Lean Meta Elab Tactic Manifolds

structure Context where
  level : Level
  args : Array Expr
  zero : Expr
  one : Expr
  negOne : Expr
  add : Expr
  mul : Expr

def Context.app (c : Context) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (mkAppN (mkConst n [c.level]) c.args) xs

structure Atom where
  id : Nat
  e : Expr
  d : Nat

inductive NormalForm where
| zero (e : Expr) (d : Nat)
| sca (e x : Expr)
| hor (e : Expr) (d : Nat) (a : Atom) (p r : NormalForm)
deriving Inhabited

def NormalForm.e : NormalForm → Expr
| .zero e _ | .sca e _ | .hor e .. => e

def NormalForm.d : NormalForm → Nat
| .zero _ d | .hor _ d .. => d
| .sca .. => 0

def lit := mkNatLit
def Atom.i (a : Atom) := lit a.d
def NormalForm.i (p : NormalForm) := lit p.d

def Context.z (c : Context) (d : Nat) : NormalForm :=
  .zero (c.app ``z #[lit d]) d

def Context.s (c : Context) (x : Expr) : NormalForm :=
  .sca (c.app ``sc #[x]) x

def Context.h (c : Context) (a : Atom) (p r : NormalForm) : NormalForm :=
  .hor (c.app ``hor #[a.i,p.i,a.e,p.e,r.e]) r.d a p r

/-- An operation returns the new NormalForm and a proof
`operation = newNF`. -/
abbrev Res := NormalForm × Expr

def plus (c : Context) (fuel : Nat) (l r : NormalForm) : MetaM Res := do
  let fuel+1 := fuel | throwError "blade: expression too deep"
  Core.checkSystem "blade"
  match l, r with
  | .zero .., _ => return (r, c.app ``addZL #[r.i,r.e])
  | _, .zero .. => return (l, c.app ``addZR #[l.i,l.e])
  | .sca _ x, .sca _ y =>
    return (c.s (mkApp2 c.add x y), c.app ``addSc #[x,y])
  | .hor _ _ a p t, .hor _ _ b q s =>
    if a.id < b.id then
      let (v,hv) ← plus c fuel t r
      return (c.h a p v, c.app ``addLT #[a.i,p.i,a.e,p.e,t.e,r.e,v.e,hv])
    else if b.id < a.id then
      let (v,hv) ← plus c fuel l s
      return (c.h b q v, c.app ``addGT #[b.i,q.i,b.e,q.e,s.e,l.e,v.e,hv])
    else
      let (u,hu) ← plus c fuel p q
      let (v,hv) ← plus c fuel t s
      return (c.h a u v, c.app ``addSame
        #[a.i,p.i,a.e,p.e,t.e,q.e,s.e,u.e,v.e,hu,hv])
  | _, _ => throwError "blade: expected equal degrees"
termination_by structural fuel

def scale (c : Context) (fuel : Nat) (x : Expr) (q : NormalForm) : MetaM Res := do
  let fuel+1 := fuel | throwError "blade: expression too deep"
  match q with
  | .zero .. => return (q, c.app ``smulZ #[q.i,x])
  | .sca _ y => return (c.s (mkApp2 c.mul x y), c.app ``smulSc #[x,y])
  | .hor _ _ a p r =>
    Core.checkSystem "blade"
    let (u,hu) ← scale c fuel x p
    let (v,hv) ← scale c fuel x r
    return (c.h a u v, c.app ``smulHor #[a.i,p.i,x,a.e,p.e,r.e,u.e,v.e,hu,hv])
termination_by structural fuel

/-- Make a Horner node, pruning if necessary. -/
def smart (c : Context) (a : Atom) (p r : NormalForm) : Res :=
  if let .zero .. := p then
    (r, c.app ``prune #[a.i,p.i,a.e,r.e])
  else
    let u := c.h a p r
    (u, c.app ``same #[u.i,u.e])

def insAtom (c : Context) (fuel : Nat) (a : Atom) (q : NormalForm) : MetaM Res := do
  let fuel+1 := fuel | throwError "blade: expression too deep"
  if let .zero .. := q then
    return (c.z (a.d + q.d), c.app ``wedgeZR #[a.i,q.i,a.e])
  if let .hor _ _ b p r := q then
    Core.checkSystem "blade"
    if a.id == b.id && a.d % 2 == 1 then
      -- duplicate odd atom
      let (u,hu) ← insAtom c fuel a r
      return (u, c.app ``insertSameOdd #[lit (a.d/2),p.i,a.e,p.e,r.e,u.e,hu])
    if b.id < a.id then
      let (u,hu) ← insAtom c fuel a p
      let (v,hv) ← insAtom c fuel a r
      let (w,hw) ← scale c fuel (mkApp2 (mkConst ``sgn) a.i b.i) u
      let (t,ht) := smart c b w v
      return (t, c.app ``insertLater
        #[a.i,b.i,p.i,a.e,b.e,p.e,r.e,u.e,v.e,w.e,t.e,hu,hv,hw,ht])
  -- a becomes the root
  return (c.h a q (c.z (a.d + q.d)), c.app ``insertFirst #[a.i,q.i,a.e,q.e])
termination_by structural fuel

def times (c : Context) (fuel : Nat) (l q : NormalForm) : MetaM Res := do
  let fuel+1 := fuel | throwError "blade: expression too deep"
  match l, q with
  | .zero .., _ => return (c.z (l.d + q.d), c.app ``wedgeZL #[l.i,q.i,q.e])
  | _, .zero .. => return (c.z (l.d + q.d), c.app ``wedgeZR #[l.i,q.i,l.e])
  | .sca _ x, _ =>
    let (u,hu) ← scale c fuel x q
    return (u, c.app ``wedgeScL #[q.i,x,q.e,u.e,hu])
  | _, .sca _ x =>
    let (u,hu) ← scale c fuel x l
    return (u, c.app ``wedgeScR #[l.i,x,l.e,u.e,hu])
  | .hor _ _ a p r, _ =>
    let (u,hu) ← times c fuel p q
    let (v,hv) ← times c fuel r q
    let (w,hw) ← insAtom c fuel a u
    let (t,ht) ← plus c fuel w v
    return (t, c.app ``wedgeHor
      #[a.i,p.i,q.i,a.e,p.e,r.e,q.e,u.e,v.e,w.e,t.e,hu,hv,hw,ht])
termination_by structural fuel

structure State where
  atoms : Array Atom := #[]
  cache : Std.HashMap Expr Res := {}

abbrev M := StateRefT State MetaM

def atomic (c : Context) (d : Nat) (e : Expr) : M Res := do
  if d == 0 then
    return (c.s (c.app ``coef #[e]), c.app ``atSc #[e])
  let atoms := (← get).atoms
  let a ← if let some a ← atoms.findM? (fun a =>
      if a.d == d then withReducibleAndInstances (isDefEq e a.e) else pure false) then
    pure a
  else
    let a : Atom := { id := atoms.size, e, d }
    modify fun s => { s with atoms := atoms.push a }
    pure a
  return (c.h a (c.s c.one) (c.z d), c.app ``atAtom #[a.i,a.e])

def degree (d : Expr) : MetaM Nat := do
  if let some n ← getNatValue? (← whnfD d) then return n
  throwError "blade: expected concrete degree, got {d}"

/-- Recognize the supported syntactic operations on real forms and
normalize recursively. -/
def normalize (c : Context) (fuel d : Nat) (e : Expr) : M Res := do
  let fuel+1 := fuel | throwError "blade: expression too deep"
  let e := e.consumeMData.headBeta.consumeMData
  if let some res := (← get).cache[e]? then return res
  let i := lit d
  let res ← match_expr e with
  | HAdd.hAdd _ _ _ _ a b =>
    let (p,ha) ← normalize c fuel d a
    let (q,hb) ← normalize c fuel d b
    let (t,ht) ← plus c fuel p q
    pure (t, c.app ``normAdd #[i,a,b,p.e,q.e,t.e,ha,hb,ht])
  | HSub.hSub _ _ _ _ a b =>
    let (p,ha) ← normalize c fuel d a
    let (q,hb) ← normalize c fuel d b
    let (u,hu) ← scale c fuel c.negOne q
    let (t,ht) ← plus c fuel p u
    pure (t, c.app ``normSub #[i,a,b,p.e,q.e,u.e,t.e,ha,hb,hu,ht])
  | Neg.neg _ _ a =>
    let (p,ha) ← normalize c fuel d a
    let (t,ht) ← scale c fuel c.negOne p
    pure (t, c.app ``normNeg #[i,a,p.e,t.e,ha,ht])
  | HSMul.hSMul α _ _ _ x a =>
    if ← withReducible (isDefEq α (mkConst ``Real)) then
      let (p,ha) ← normalize c fuel d a
      let (t,ht) ← scale c fuel x p
      pure (t, c.app ``normSmul #[i,x,a,p.e,t.e,ha,ht])
    else atomic c d e
  | Alternating.scalarWedge _ _ _ _ _ _ m n a b =>
    let (p,ha) ← normalize c fuel (← degree m) a
    let (q,hb) ← normalize c fuel (← degree n) b
    let (t,ht) ← times c fuel p q
    pure (t, c.app ``normWedge #[p.i,q.i,a,b,p.e,q.e,t.e,ha,hb,ht])
  | Alternating.castDegree _ _ _ _ _ _ m _ _ a =>
    unless d == (← degree m) do throwError "blade: redeg across different degrees"
    normalize c fuel d a
  | Alternating.of0 _ _ _ _ _ _ x =>
    pure (c.s x, c.app ``doneSc #[x])
  | OfNat.ofNat _ n _ =>
    if n.rawNatLit? == some 0 then
      pure (c.z d, c.app ``doneZ #[i])
    else atomic c d e
  | _ => atomic c d e
  modify fun s => { s with cache := s.cache.insert e res }
  return res
termination_by structural fuel

def close (c : Context) (q : NormalForm) : StateRefT (Array MVarId) MetaM Expr :=
  match q with
  | .zero .. => pure (c.app ``closeZ #[q.i])
  | .sca _ x => do
    let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq x c.zero)
    modify (·.push h.mvarId!)
    return c.app ``closeSc #[x,h]
  | .hor _ _ a p r => do
    let hp ← close c p
    let hr ← close c r
    return c.app ``closeHor #[a.i,p.i,a.e,p.e,r.e,hp,hr]

def run (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let some (_,lhs,_) := type.eq? | throwError "blade: expected form equality"
  let probe ← mkAppOptM ``finish #[none,none,none,none,some lhs]
  let #[E,i,j,d,_] := probe.getAppArgs | throwError "blade: expected a real form"
  let [level] := probe.getAppFn.constLevels! | throwError "blade: unknown universe"
  let R := mkConst ``Real
  let zero ← mkNumeral R 0
  let one ← mkNumeral R 1
  let c := {
    level, args := #[E,i,j], zero, one,
    negOne := ← mkAppM ``Neg.neg #[one],
    add := (← mkAppM ``HAdd.hAdd #[one,one]).appFn!.appFn!,
    mul := (← mkAppM ``HMul.hMul #[one,one]).appFn!.appFn!
  }
  let (t,p) ← (normalize c 512 (← degree d) lhs).run' {}
  let (h, goals) ← (close c t).run #[]
  let proof := mkApp3 probe t.e p h
  -- Also diagnose nonstandard instances (e.g. heterogeneous addition).
  Meta.check proof
  unless ← isDefEq (← inferType proof) type do
    throwError "blade: expected a zero RHS"
  goal.assign proof
  return goals.toList

elab &"blade_horner" : tactic => liftMetaTactic run

end Yamabe.Surgery.WedgeIdentities.Tactic
end

public section
namespace Yamabe.Surgery

open Manifolds

/-- Reduce a real/complex form equality to real scalar goals. -/
macro &"blade_coeffs" : tactic =>
  `(tactic| (
    (first | apply complex_ext | skip) <;>
      apply sub_eq_zero.mp <;>
      simp (failIfUnchanged := false) only [
        complexArea, rePart_zero, rePart_neg, rePart_add, rePart_smul_real, rePart_smul,
        rePart_redeg, rePart_of0, rePart_swedge, rePart_complexWedge, rePart_complex,
        rePart_complexPair, rePart_conjPart,
        imPart_zero, imPart_neg, imPart_add, imPart_smul_real, imPart_smul,
        imPart_redeg, imPart_of0, imPart_swedge, imPart_complexWedge, imPart_complex,
        imPart_complexPair, imPart_conjPart,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
        Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.real_smul, smul_eq_mul,
        rePart_sub, imPart_sub, Complex.sub_re, Complex.sub_im,
        sub_zero, zero_sub, neg_neg, neg_zero, zero_add, add_zero, one_smul, zero_smul,
        smul_zero, one_mul, mul_one, zero_mul, mul_zero
      ] <;>
      blade_horner <;>
      simp (failIfUnchanged := false) only [
        WedgeIdentities.sgn, WedgeIdentities.coef, Nat.reduceMul, pow_one, pow_zero,
        neg_mul, mul_neg, mul_one, one_mul, neg_neg, neg_zero,
        zero_add, add_zero, zero_mul, mul_zero
      ]))

/-- Try to prove a real/complex form equality. May leave unsolved
scalar goals if `ring` is insufficient. -/
macro &"blade" : tactic => `(tactic| blade_coeffs <;> try ring1)

end Yamabe.Surgery

end

end OAI

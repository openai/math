module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack
public import OAI.NumberTheory.Langlands.PhaseData.Uniform

/-!
# Restriction laws at possibly ramified places

Extension of the interface `OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram`; still in the
dual
variance. Cf. P7 jordan FS:packets:interpolation, coincidence, splitting,
and rational-effectivity §9 for grouping by wild contacts. We include only
what is used. All laws except `reset` concern jets or stacks at an unchanged
hub coordinate; e.g. splitting is in the jet itself, hence available before
mapping to any slab. No “late” stacks; explicit `reset` law comparing sheets
to horizontal kernels through a controlled depth.

`PlaceDiagram.Wild`: sheet interpolation, matching of order prefixes up to
a given depth, reset, defect bound on splitting when cross-contacts are all
the same, and existence of critical tilted cuts splitting even exactly
in the tame-depth case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac
open Real (exp)

variable {V A G : Type}

/-- The range of heights of critical tilt at age `0` is between
`alt w X.l` and `alt w X.r`. -/
def Stack.alt (X : Stack G) (P : PhaseData G) (w s : ℝ) : ℝ :=
  X.total w * (P.L / P.e) * exp s

namespace PlaceDiagram

variable {C : Ac} [Abel C] (p : PlaceDiagram C A G)

def joint {ι : Type} [Fintype ι] (r : ℝ) (w : ι → ℝ) (J : ι → Band G)
    (x : A → ℝ) (l t : ℝ) : Sb (p.slab x l t) :=
  Finset.univ.sup fun i => ((p.emit r (w i) (J i) x).seg l t).range

/-- The subgroup of labels `Y` in the stack `X` (via `send`). -/
def group (r w : ℝ) (X : Stack G) (l t : ℝ) (Y : Stack G) :
    Sb (p.jet r w X.band l t) :=
  ((p.send r w Y.band r w X.band).seg l t).range

section

variable [Measured C] (P : PhaseData G) (n : ℝ) (r w : ℝ) (X : Stack G) (l t : ℝ)

/-- Laws of a critical tilt `z` in one stack on one window.
Index `d` sweeps depth; `z d` is the subobject through depth `d`
*plus* the tilt. It gives more height to younger layers. -/
structure TiltLaw (z : ℝ → Sb (p.jet r w X.band l t)) : Prop where
  mono {d d'} (h : l ≤ d) (hdd' : d ≤ d') (h' : d' + X.alt P w X.r ≤ t) :
    z d ≤ z d'
  /-- Length on tilted layers is the same as on flat layers. -/
  len_group {d d'} (h : l ≤ d) (hdd' : d ≤ d') (h' : d' + X.alt P w X.r ≤ t)
      {Y} (hY : X.Sub Y) :
    (len C).sb (z d' ⊓ p.group r w X l t Y) - (len C).sb (z d ⊓ p.group r w X l t Y) =
      n * (d' - d) * mass w Y.band
  /-- With cross-contact exactly the tame depth, the two groups have
  disjoint images on each tilted layer, hence split the stack there. -/
  split {d} (h : l ≤ d) (h' : d + X.alt P w X.r ≤ t)
      {Y Z} (hYZ : X.Split P (P.L / P.e) Y Z) :
    (z d ⊔ p.group r w X l t Y) ⊓ (z d ⊔ p.group r w X l t Z) = z d
  /-- Lower and upper staircase bounds in the (order, depth) plane. -/
  sandwich {d} (h : l ≤ d) (h' : d + X.alt P w X.r ≤ t) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    let age := ((p.send r (s*w) X.band r w X.band).seg l t).range
    let cut a := ((p.jet r w X.band).ch l (d + (1-s) * a) l t).range
    age ⊓ cut (X.alt P w X.l) ≤ z d ∧ z d ≤ age ⊔ cut (X.alt P w X.r)

end

variable (W : World V A G) (v : V) (P : PhaseData G) (n : ℝ)
variable [Measured C] [Fintype A]

/-- Existence of critical tilts compatible between matching stacks. -/
def HasTilt (r l t : ℝ) : Prop :=
  ∃ z : ∀ (w : ℝ) (X : Stack G), ℝ → Sb (p.jet r w X.band l t),
    (∀ ⦃w : ℝ⦄ ⦃X : Stack G⦄, 0 ≤ w → X.Valid P W.span →
      p.TiltLaw P n r w X l t (z w X)) ∧
    ∀ ⦃w u : ℝ⦄ ⦃X Y : Stack G⦄, 0 ≤ w → 0 ≤ u → X.Valid P W.span → Y.Valid P W.span →
      X.Shift P 0 Y → X.total w = Y.total u →
      ∀ ⦃x⦄, 0 ≤ width x → W.hub v x ≤ r →
      ∀ ⦃d⦄, l ≤ d → d + X.alt P w X.r ≤ t →
        ((p.slab x).ch l d l t).range ⊔ ((p.emit r w X.band x).seg l t).push (z w X d) =
        ((p.slab x).ch l d l t).range ⊔ ((p.emit r u Y.band x).seg l t).push (z u Y d)

structure Wild : Prop where
  sheet {ι : Type} [Fintype ι] {x} (hx : 0 ≤ width x) {r} (hr : r = W.hub v x)
      (w : ι → ℝ) (J : ι → Band G) (hw : 0 ≤ w) (hJ : ∀ i, W.Short (J i))
      (apart : Pairwise fun i j => P.Apart ((J i).profile (w i)) ((J j).profile (w j)))
      (uniform : P.Uniform (∑ i, (J i).profile (w i)))
      {l t} (hlt : l ≤ t) :
    (len C).sb (p.joint r w J x l t) =
      n * (t - l) * min (width x) (∑ i, mass (w i) (J i))
  /-- Reset sandwich. Sheet fills *all* phase positions at a common total
  order; compare changing that one address. -/
  reset {ι : Type} [Fintype ι] {a} (ha : W.addr v = some a)
      {x y : A → ℝ} (hyx : y ≤ x) (hxy : ∀ i, i ≠ a → x i = y i)
      (hy : 0 ≤ width y) {r} (hr : r = W.hub v x)
      (w : ι → ℝ) (J : ι → Band G) (hw : 0 ≤ w) (hJ : ∀ i, W.Short (J i))
      (apart : Pairwise fun i j => P.Apart ((J i).profile (w i)) ((J j).profile (w j)))
      {b : ℝ} (hb : 0 ≤ b) (fill : ∀ s r, P.fold (∑ i, (J i).profile (w i)) s r = b)
      {c} (hc : ∀ i, c ≤ (J i).left)
      {l t} (hlt : l ≤ t) :
    let u := x a - y a
    let m := b * (P.L / P.e)
    let K := ((p.shrink x y).seg l t).ker
    let S := p.joint r w J x l t
    (t - l ≤ (m - u) * exp c → K ≤ S) ∧
      (t - l ≤ (u - m) * exp c → S ≤ K)
  coincide (r : ℝ) {w u} (hw : 0 ≤ w) (hu : 0 ≤ u)
      {X Y : Stack G} (hX : X.Valid P W.span) (hY : Y.Valid P W.span)
      {j} (shift : X.Shift P j Y) (hwu : X.total w ≤ Y.total u)
      {l t} (hlt : l ≤ t)
      (depth : t - l ≤ (Y.total u - X.total w) * (P.L / P.e) * exp (min X.l Y.l)) :
    ∃ f : Mor (p.jet r w X.band l t) (p.jet r u Y.band l t), f.Monic ∧
      ∀ ⦃x⦄, 0 ≤ width x → W.hub v x ≤ r →
        f ≫ₐ (p.emit r u Y.band x).seg l t = (p.emit r w X.band x).seg l t
  defect (r : ℝ) {w} (hw : 0 ≤ w) {X Y Z : Stack G} (hX : X.Valid P W.span)
      {c} (hYZ : X.Split P c Y Z)
      {l t} (hlt : l ≤ t) :
    (len C).sb (p.group r w X l t Y ⊓ p.group r w X l t Z) ≤
      n * mass w Y.band * Z.total w * c * exp X.r
  tilt (r l t : ℝ) : p.HasTilt W v P n r l t

end PlaceDiagram

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Kit

/-!
# Early kits

Asymptotic package on a filter. For each fixed test, eventually
the kit laws (and wild laws) are required exactly, with length
normalizations by a fixed constant. We strengthen the bare
requirements slightly to simplify applications:

* Even at nodes of negative width eventually rank must be `max (width x) 0`.
* Similarly jets at arbitrary fixed masks, orders (`max w 0`).
* Jet morphism laws even without shortness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac
open Filter Real

namespace PlaceDiagram

variable {A G V I : Type} [Fintype A]
variable {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable (F : Filter I) (p : ∀ i, PlaceDiagram (C i) A G)
  (W : World V A G) (v : V) (P : PhaseData G) (n : ℝ)

structure EarlyBasic : Prop where
  slab x : ∀ᶠ i in F, Win.Law ((p i).slab x) (n * max (width x) 0)
  shrink_self {x} (hx : 0 ≤ width x) :
    ∀ᶠ i in F, (p i).shrink x x = aid _
  shrink_trans {x y z} (hyx : y ≤ x) (hzy : z ≤ y) (hz : 0 ≤ width z) :
    ∀ᶠ i in F, (p i).shrink x y ≫ₐ (p i).shrink y z = (p i).shrink x z
  shrink_epi {x y} (hyx : y ≤ x) (hy : 0 ≤ width y) (l t : ℝ) :
    ∀ᶠ i in F, (((p i).shrink x y).seg l t).Epic
  crt {x y z} (h : y ⊔ z = x) (hw : 0 ≤ width (y ⊓ z)) (l t : ℝ) :
    ∀ᶠ i in F,
      (((p i).shrink x y).seg l t).ker ⊓ (((p i).shrink x z).seg l t).ker = ⊥
  jet r w J : ∀ᶠ i in F, Win.Law ((p i).jet r w J) (n * mass (max w 0) J)
  send_self r w J : ∀ᶠ i in F, (p i).send r w J r w J = aid _
  send_trans {r s t w u z J K L}
      (hsr : s ≤ r) (hts : t ≤ s)
      (hwu : w ≤ u) (huz : u ≤ z)
      (hJK : J ≤ K) (hKL : K ≤ L) :
    ∀ᶠ i in F, (p i).send r w J s u K ≫ₐ (p i).send s u K t z L =
      (p i).send r w J t z L
  send_mono r {w u J K} (hwu : w ≤ u) (hJK : J ≤ K) (l t : ℝ) :
    ∀ᶠ i in F, (((p i).send r w J r u K).seg l t).Monic
  send_emit {x r s w u J K} (hx : 0 ≤ width x)
      (hsr : s ≤ r) (hs : W.hub v x ≤ s)
      (hwu : w ≤ u) (hJK : J ≤ K) :
    ∀ᶠ i in F, (p i).send r w J s u K ≫ₐ (p i).emit s u K x = (p i).emit r w J x
  emit_shrink {x y r} (hyx : y ≤ x) (hy : 0 ≤ width y)
      (hr : W.hub v x ≤ r) (w J) :
    ∀ᶠ i in F, (p i).emit r w J x ≫ₐ (p i).shrink x y = (p i).emit r w J y

def EarlyForward (r w : ℝ) (J : Band G) (u : ℝ) (K : Band G) (l t : ℝ) : Prop :=
  ∃ f : ∀ i, Mor ((p i).jet r w J l t) ((p i).jet r u K l t),
    (∀ᶠ i in F, (f i).Monic) ∧
    ∀ ⦃x⦄, 0 ≤ width x → W.hub v x ≤ r →
      ∀ᶠ i in F, f i ≫ₐ ((p i).emit r u K x).seg l t = ((p i).emit r w J x).seg l t

structure EarlyOrdinary : Prop where
  cover {ι : Type} [Fintype ι] (r : ℝ) {w J} (hw : 0 ≤ w) (hJ : W.Short J)
      (K : ι → Band G) (h : Finset.univ.sup K = J) (l t : ℝ) :
    ∀ᶠ i in F, (Finset.univ.sup fun j => (((p i).send r w (K j) r w J).seg l t).range) = ⊤
  sheet {ι : Type} [Fintype ι] {x} (hx : 0 ≤ width x) {r} (hr : r = W.hub v x)
      {w} (hw : 0 ≤ w) (J : ι → Band G) (hJ : ∀ j, W.Short (J j)) (hs : W.Sheet v J)
      {l t} (hlt : l ≤ t) :
    ∀ᶠ i in F, (len (C i)).sb ((p i).joint r (fun _ => w) J x l t) =
      n * (t - l) * min (width x) (∑ j, mass w (J j))
  forward (r : ℝ) {w u J K} (hw : 0 ≤ w) (hwu : w ≤ u)
      (hJ : W.Short J) (hK : W.Short K) (hp : W.Pair v J K) {l t}
      (hlt : t - l ≤ (u - w) * (exp K.left * W.L v)) :
    EarlyForward F p W v r w J u K l t
  reverse {x} (hx : 0 ≤ width x) {r} (hr : W.hub v x ≤ r)
      {w u u' J K} (hu' : 0 ≤ u') (hu : u' ≤ u) (hw : u - u' ≤ w)
      (hJ : W.Short J) (hK : W.Short K) (hp : W.Pair v J K)
      {l s t} (hst : s ≤ t)
      (hls : s - l ≤ (w - (u - u')) * (exp K.left * W.L v))
      (hlt : (w + u') * (exp K.right * W.L v) ≤ t - l) :
    ∀ᶠ i in F,
      (((p i).emit r u K x).seg l s ≫ₐ ((p i).slab x).ch l s l t).range ≤
        (((p i).emit r w J x).seg l t).range ⊔ (((p i).emit r u' K x).seg l t).range

structure EarlyTiltLaw (r w : ℝ) (X : Stack G) (l t : ℝ)
    (z : ℝ → ∀ i, Sb ((p i).jet r w X.band l t)) : Prop where
  mono {d d'} (h : l ≤ d) (hdd' : d ≤ d') (h' : d' + X.alt P w X.r ≤ t) :
    ∀ᶠ i in F, z d i ≤ z d' i
  len_group {d d'} (h : l ≤ d) (hdd' : d ≤ d') (h' : d' + X.alt P w X.r ≤ t)
      {Y} (hY : X.Sub Y) :
    ∀ᶠ i in F,
      let g := (p i).group r w X l t Y
      (len _).sb (z d' i ⊓ g) - (len _).sb (z d i ⊓ g) = n * (d' - d) * mass w Y.band
  split {d} (h : l ≤ d) (h' : d + X.alt P w X.r ≤ t)
      {Y Z} (hYZ : X.Split P (P.L / P.e) Y Z) :
    ∀ᶠ i in F,
      (z d i ⊔ (p i).group r w X l t Y) ⊓ (z d i ⊔ (p i).group r w X l t Z) = z d i
  sandwich {d} (h : l ≤ d) (h' : d + X.alt P w X.r ≤ t) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∀ᶠ i in F,
      let age := (((p i).send r (s*w) X.band r w X.band).seg l t).range
      let cut a := (((p i).jet r w X.band).ch l (d + (1-s) * a) l t).range
      age ⊓ cut (X.alt P w X.l) ≤ z d i ∧ z d i ≤ age ⊔ cut (X.alt P w X.r)

def EarlyHasTilt (r l t : ℝ) : Prop :=
  ∃ z : ∀ (w : ℝ) (X : Stack G), ℝ → ∀ i, Sb ((p i).jet r w X.band l t),
    (∀ ⦃w : ℝ⦄ ⦃X : Stack G⦄, 0 ≤ w → X.Valid P W.span →
      EarlyTiltLaw F p P n r w X l t (z w X)) ∧
    ∀ ⦃w u : ℝ⦄ ⦃X Y : Stack G⦄, 0 ≤ w → 0 ≤ u → X.Valid P W.span → Y.Valid P W.span →
      X.Shift P 0 Y → X.total w = Y.total u →
      ∀ ⦃x⦄, 0 ≤ width x → W.hub v x ≤ r →
      ∀ ⦃d⦄, l ≤ d → d + X.alt P w X.r ≤ t →
        ∀ᶠ i in F,
          let cut := (((p i).slab x).ch l d l t).range
          cut ⊔ (((p i).emit r w X.band x).seg l t).push (z w X d i) =
          cut ⊔ (((p i).emit r u Y.band x).seg l t).push (z u Y d i)

structure EarlyWild : Prop where
  sheet {ι : Type} [Fintype ι] {x} (hx : 0 ≤ width x) {r} (hr : r = W.hub v x)
      (w : ι → ℝ) (J : ι → Band G) (hw : 0 ≤ w) (hJ : ∀ i, W.Short (J i))
      (apart : Pairwise fun i j => P.Apart ((J i).profile (w i)) ((J j).profile (w j)))
      (uniform : P.Uniform (∑ i, (J i).profile (w i)))
      {l t} (hlt : l ≤ t) :
    ∀ᶠ i in F, (len _).sb ((p i).joint r w J x l t) =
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
    ∀ᶠ i in F,
      let u := x a - y a
      let m := b * (P.L / P.e)
      let K := (((p i).shrink x y).seg l t).ker
      let S := (p i).joint r w J x l t
      (t - l ≤ (m - u) * exp c → K ≤ S) ∧
        (t - l ≤ (u - m) * exp c → S ≤ K)
  coincide (r : ℝ) {w u} (hw : 0 ≤ w) (hu : 0 ≤ u)
      {X Y : Stack G} (hX : X.Valid P W.span) (hY : Y.Valid P W.span)
      {j} (shift : X.Shift P j Y) (hwu : X.total w ≤ Y.total u)
      {l t} (hlt : l ≤ t)
      (depth : t - l ≤ (Y.total u - X.total w) * (P.L / P.e) * exp (min X.l Y.l)) :
    EarlyForward F p W v r w X.band u Y.band l t
  defect (r : ℝ) {w} (hw : 0 ≤ w) {X Y Z : Stack G} (hX : X.Valid P W.span)
      {c} (hYZ : X.Split P c Y Z)
      {l t} (hlt : l ≤ t) :
    ∀ᶠ i in F, (len _).sb ((p i).group r w X l t Y ⊓ (p i).group r w X l t Z) ≤
      n * mass w Y.band * Z.total w * c * exp X.r
  tilt (r l t : ℝ) : EarlyHasTilt F p W v P n r l t

end PlaceDiagram

namespace Kit

variable {V A G I J : Type} [Fintype A] {n : I → ℝ} {e : V → I}
variable (F : Filter J) {R : J → AR n} (K : ∀ i, Kit (R i) e A G)
  (W : World V A G) (r : ℝ)

structure EarlyValid (c : ∀ i, (R i).Stationary) : Prop where
  injective : Function.Injective e
  weights v : W.n v = n (e v)
  len_row x : ∀ᶠ i in F, len _ ((R i).gen ((K i).row x)) = r * max (width x) 0
  basic v : PlaceDiagram.EarlyBasic F (fun i => (K i).loc v) W v r
  ordinary {v} (hv : v ∈ W.ordinary) :
    PlaceDiagram.EarlyOrdinary F (fun i => (K i).loc v) W v r
  move v {x} (hx : 0 ≤ width x) {r} (hr : W.hub v x ≤ r) (w J s a b) :
    ∀ᶠ i in F,
      ((c i).clock (e v) ((K i).row x)).move s ((((K i).loc v).emit r w J x).seg a b).range =
        ((((K i).loc v).emit r w J x).seg (a+s) (b+s)).range
  marker v {x} (hx : 0 ≤ width x) (w J a b) :
    ∀ᶠ i in F,
      ((((K i).loc v).emit (W.hub v x) w J x).seg a b).range ≤
        (R i).sp (e v) ((K i).mark x w J) a b

def EarlyBounded (B : Budget G) : Prop :=
  ∀ ⦃x⦄, 0 ≤ width x → ∀ ⦃d T w : ℝ⦄, 0 ≤ d → 0 ≤ T → 0 < w → ∀ ⦃J⦄, W.Short J →
    ∀ ⦃err⦄, B (width x) d T w J err → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∀ᶠ i in F, ∃ U : Sb ((R i).gen ((K i).row x)),
      -(R i).d ((K i).row x) U +
        ((d * (len _).sb U +
          T * ((len _).sb (U ⊔ (K i).mark x w J) - (len _).sb U) : ℝ) : EReal) ≤
      (r * (width x * cost w J + d * mass w J + err + ε) : ℝ)

end Kit

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr

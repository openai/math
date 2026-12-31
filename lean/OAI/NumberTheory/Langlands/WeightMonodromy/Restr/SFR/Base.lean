module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Simultaneous Frobenius restrictions: local statement

Paper 7 Part 6, `diagram:main` and `diagram:descent`. **All arrows (and categories)
in the opposite direction** from the statement in the paper.

See `Theorem` for the full target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type}

/-! Y = labels. Option A = addresses; none is the right-padding address,
which is never a tracked prime's address. H,K = widths. -/

def Right (x : Option A → ℝ) : Prop :=
  ∀ a : A, x (some a) = 0

structure Increment [Fintype A] (H K : ℝ) (x : Option A → ℝ) : Prop where
  nonneg : 0 ≤ x
  small : 0 ≤ K
  eq : H = K + width x

/-- Parameters at a tracked place. -/
structure Site (A Y : Type) where
  n : ℝ
  addr : Option A
  L : ℝ
  frob : Equiv.Perm Y

namespace Site

variable (s : Site A Y)

/-- Slab-width increment at this prime's address (0 if not an address). -/
def here (x : Option A → ℝ) : ℝ :=
  s.addr.elim 0 (fun a => x (some a))

def h (x : Option A → ℝ) : ℝ := s.here x / s.L

/-! Masks J : Band Y are bounded finite unions of intervals (at each
label), endpoints disregarded. Coordinate s in Band is **minus log(radius)**. -/

/-- Radius ratio at most p. -/
def Fits (J : Band Y) : Prop := J.span ≤ s.L

def ν (J : Band Y) : ℝ := Real.exp J.left * s.L

/-- `J` projects bijectively onto a union of whole circles. -/
def Sheet {ι : Type} [Fintype ι] (J : ι → Band Y) : Prop :=
  ∃ U : Y → ℝ, (∀ g, U g = 0 ∨ U g = 1) ∧
    ∀ t g, ∑ i, ((J i).profile 1).fold s.L s.frob⁻¹ t g = U g

/-- (low, high) masks in the collision rules. -/
def Pair (J K : Band Y) : Prop :=
  ∃ b : ℕ, 0 < b ∧ K = J.shift (-(b * s.L)) (s.frob ^ b)

end Site

variable {C : Ac}

section

variable [Fintype A] (X : ℝ → C) (shrink : ∀ H K, (Option A → ℝ) → Mor (X H) (X K))

structure Action [Abel C] : Prop where
  epic {H K x} (hx : Increment H K x) : (shrink H K x).Epic
  self {H} (hH : 0 ≤ H) : shrink H H 0 = aid _
  trans {H K M x y} (hx : Increment H K x) (hy : Increment K M y) :
    shrink H K x ≫ₐ shrink K M y = shrink H M (x+y)

/-- Chinese remainder, including splitting into disjoint groups of addresses. -/
def CRT : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → Option A → ℝ), 0 ≤ x →
    (Pairwise fun i j => x i ⊓ x j = 0) →
    (bipro.lift fun i =>
      shrink (∑ j, width (x j)) (width (x i)) ((∑ j, x j) - x i)).IsIso

end

/-! Slabs, jets use vertical-window notation Win. `X a b` for height interval
[a,b]. Functorial in (a,b) via maps `ch`. Win.Law requires exact sequences
for cuts, and length a stated rate times (b-a), for a≤b; zero for b≤a.
Morphisms commute with changes in (a,b), written `seg a b` on segments.

Parameters allowed beyond their domain of interest for convenience
(e.g., widths may formally be negative); rules apply in stated ranges. -/

structure Slabs (C : Ac) (A : Type) where
  slab (H : ℝ) : Win C
  shrink (H K : ℝ) (x : Option A → ℝ) : Mor (slab H) (slab K)

/-- Restrictions (slab ⇢ jet target, written in dual direction). -/
structure Jets (Y : Type) (P : Slabs C A) where
  jet (w : ℝ) (J : Band Y) : Win C
  emit (H w : ℝ) (J : Band Y) : Mor (jet w J) (P.slab H)
  send (w : ℝ) (J : Band Y) (u : ℝ) (K : Band Y) : Mor (jet w J) (jet u K)
  T (x : Option A → ℝ) (w : ℝ) (J : Band Y) : Mor (jet w J) (jet w J)

variable [Abel C] [Measured C] [Fintype A]

structure Slabs.Law (P : Slabs C A) (n : ℝ) : Prop where
  slab {H} (hH : 0 ≤ H) : Win.Law (P.slab H) (n * H)
  action (a b) : Action _ (fun H K x => (P.shrink H K x).seg a b)
  crt (a b) : CRT _ (fun H K x => (P.shrink H K x).seg a b)

namespace Jets

variable {P : Slabs C A} (Q : Jets Y P) (s : Site A Y)

structure Law : Prop where
  jet {w J} (hw : 0 ≤ w) (hJ : s.Fits J) :
    Win.Law (Q.jet w J) (s.n * mass w J)
  monic {w u J K} (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K) (hK : s.Fits K) (a b : ℝ) :
    ((Q.send w J u K).seg a b).Monic
  send_emit {w u J K H} (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K) (hK : s.Fits K)
      (hH : 0 ≤ H) :
    Q.send w J u K ≫ₐ Q.emit H u K = Q.emit H w J
  send_self {w J} (hw : 0 ≤ w) (hJ : s.Fits J) : Q.send w J w J = aid _
  send_trans {w u r J K L} (hw : 0 ≤ w) (hwu : w ≤ u) (hur : u ≤ r)
      (hJK : J ≤ K) (hKL : K ≤ L) (hL : s.Fits L) :
    Q.send w J u K ≫ₐ Q.send u K r L = Q.send w J r L
  partition {ι : Type} [Fintype ι] {w K} (hw : 0 ≤ w) (hK : s.Fits K)
      (J : ι → Band Y) (h : Finset.univ.sup J = K)
      (disj : Pairwise fun i j => Disjoint (J i) (J j)) (a b : ℝ) :
    (bipro.desc fun i => (Q.send w (J i) w K).seg a b).IsIso
  interpolation {ι : Type} [Fintype ι] {H} (hH : 0 ≤ H) {w} (hw : 0 ≤ w)
      (J : ι → Band Y) (hJ : ∀ i, s.Fits (J i)) (hs : s.Sheet J)
      {a b} (hab : a ≤ b) :
    (len C).rk (bipro.desc fun i => (Q.emit H w (J i)).seg a b) =
      s.n * (b-a) * min H (∑ i, mass w (J i))
  /-- In particular, collision1 intertwiners are unique when they exist;
  compatibility (e.g. with refinement) can be tested on a wide slab. -/
  emit_monic {w J H} (hw : 0 ≤ w) (hJ : s.Fits J) (h : w*s.L ≤ H) (a b : ℝ) :
    ((Q.emit H w J).seg a b).Monic
  collision1 {l j J K} (hl : 0 ≤ l) (hlj : l ≤ j)
      (hJ : s.Fits J) (hK : s.Fits K) (hp : s.Pair J K)
      {a b} (hc : b-a ≤ (j-l) * s.ν K) :
    ∃ f : Mor (Q.jet l J a b) (Q.jet j K a b), f.Monic ∧
      ∀ ⦃H⦄, 0 ≤ H → f ≫ₐ (Q.emit H j K).seg a b = (Q.emit H l J).seg a b
  collision2 {H} (hH : 0 ≤ H) {h j l J K} (hh : 0 < h) (hj : h ≤ j) (hl : h ≤ l)
      (hJ : s.Fits J) (hK : s.Fits K) (hp : s.Pair J K)
      {a b d} (hc : b-a ≤ (l-h) * s.ν K)
      (hd : (j+l-h) * (Real.exp K.right * s.L) ≤ d-a) :
    ((Q.emit H j K).seg a b ≫ₐ (P.slab H).ch a b a d).range ≤
      ((Q.emit H l J).seg a d).range ⊔ ((Q.emit H (j-h) K).seg a d).range
  T_add {x y w J} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hJ : s.Fits J) :
    Q.T x w J ≫ₐ Q.T y w J = Q.T (x+y) w J
  T_right {x w J} (hx : 0 ≤ x) (hr : Right x) (hw : 0 ≤ w) (hJ : s.Fits J) :
    Q.T x w J = aid _
  T_emit {x H K w J} (hx : Increment H K x) (hw : 0 ≤ w) (hJ : s.Fits J) :
    Q.T x w J ≫ₐ Q.emit K w J = Q.emit H w J ≫ₐ P.shrink H K x
  T_send {x w u J K} (hx : 0 ≤ x) (hw : 0 ≤ w) (hwu : w ≤ u)
      (hJK : J ≤ K) (hK : s.Fits K) :
    Q.T x w J ≫ₐ Q.send w J u K = Q.send w J u K ≫ₐ Q.T x u K
  T_iso {x w J} (hx : 0 ≤ x) (hz : s.here x = 0) (hw : 0 ≤ w) (hJ : s.Fits J)
      (a b : ℝ) :
    ((Q.T x w J).seg a b).IsIso
  s1 {x i j J} (hx : 0 ≤ x) (hi : 0 ≤ i) (hj : i ≤ j) (hh : i ≤ s.h x) (hJ : s.Fits J)
      {a b} (hab : a ≤ b) (hc : b-a ≤ (s.h x - i) * s.ν J) :
    ((Q.T x j J).seg a b).range ≤ ((Q.send (j-i) J j J).seg a b).range
  s2 {x j k J} (hx : 0 ≤ x) (hj : 0 ≤ j) (hJ : s.Fits J)
      {a b} (hab : a ≤ b) (hk : k = j + s.h x + 2*(b-a) / s.ν J) :
    ((Q.send j J k J).seg a b).range ≤ ((Q.T x k J).seg a b).range

end Jets
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Heights (degree convention)

Paper 7 wave-gaussian G3 and Paper 1 realization Q.
We use degree (negative height for P7), **probability** units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {I : Type*}

/-- Degree on a generic cone LMS `G`, supermodular also with any finite set of
reference adjustments at the locals `L i`. Allows tensor superadditivity instead
of additivity, convenient for limits. The usual additive property is `Exact`.

Weights `n` are normally positive, `G` a cone and pure; such hypotheses are
not bundled here.
-/
structure Height (G : LMS C) (n : I → ℝ) (L : I → LMS C) (R : ∀ i, G.Solar (L i)) where
  d {A} : G A → EReal
  top : Row C → ℝ
  ne_top {A} (x : G A) : d x ≠ ⊤
  d_zero (A) : d (0 : G A) = 0
  d_shift {A} (x : G A) (t : ℝ) : d (shift x t) = d x + ↑(t * top A)
  d_dilate {A} (x : G A) {t : ℝ} (ht : 0 ≤ t) : d (dilate t x) = ↑t * d x
  usc (A) : UpperSemicontinuous (d (A := A))
  ref_supermod {A} (s : Finset I) (z : ∀ i, L i A) :
    Supermodular fun x => d x + ↑(∑ i ∈ s, n i * (R i).J x (z i))
  d_act {A B} (e : Row.Iso A B) (x : G A) : d (G.act e x) = d x
  d_sum {A B} (h : Row.Same A B) (x : G A) (y : G B) :
    ↑h.sum.dim * d (G.sum h x y) = ↑A.dim * d x + ↑B.dim * d y
  top_mul (A B) : top (A * B) = top A + top B
  le_d_mul {A B} (x : G A) (y : G B) :
    d x + d y + ↑(rk x * top B + rk y * top A) ≤ d (G.mul x y)

namespace Height

variable {G : LMS C} {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  (H : Height G n L R)

structure Exact : Prop where
  d_mul {A B} (x : G A) (y : G B) :
    H.d (G.mul x y) = H.d x + H.d y + ↑(rk x * H.top B + rk y * H.top A)

structure Neutral : Prop where
  nonpos {A} (x : G A) : H.d x ≤ 0
  top_zero (A) : H.top A = 0

/-- Paper 7 sign convention. -/
def h {A} (x : G A) : EReal := -H.d x

/-- Reference-adjusted degree. -/
def adj {A} (s : Finset I) (z : ∀ i, L i A) (x : G A) : EReal :=
  H.d x + ↑(∑ i ∈ s, n i * (R i).J x (z i))

def adjTop {A} (s : Finset I) (z : ∀ i, L i A) : ℝ :=
  H.top A + ∑ i ∈ s, n i * rk (z i)

/-- Reference-adjusted degree with its scalar contribution removed.
Tensor-additive for exact heights. -/
def adjBar {A} (s : Finset I) (z : ∀ i, L i A) (x : G A) : EReal :=
  H.adj s z x - ↑(rk x * H.adjTop s z)

/-- Quadratic bounds recovering adjusted degrees from above,
with tensor-square stability. -/
structure Certificates (s : Finset I) where
  cert {A} : (∀ i, L i A) → G A → ℝ → ℝ → Prop
  get {A} (z : ∀ i, L i A) (x : G A) {b : ℝ} (h : H.adjBar s z x < b) :
    ∃ c, 0 ≤ c ∧ cert z x b c
  bound {A} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c)
      (y : G A) (hy : rk y = rk x) :
    H.adjBar s z y ≤ ↑(b + c * dist x y ^ 2)
  act {A B} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c) (e : A.Iso B) :
    cert (fun i => (L i).act e (z i)) (G.act e x) b c
  double {A} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c) :
    cert (fun i => (L i).mul (z i) (z i)) (G.mul x x) (2 * b) c
  scale {A} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c) {t : ℝ} (ht : 0 < t) :
    cert z (dilate t x) (t * b) (c / t)

def Regular : Prop := ∀ s, Nonempty (H.Certificates s)

end Height

/-- Paper 7 stage. Tensor additivity not bundled, see `Height.Exact`. -/
structure Stage (C : Ac) [Tensor C] [Rows C] (n : I → ℝ) where
  G : LMS C
  L : I → LMS C
  R : ∀ i, G.Solar (L i)
  ht : Height G n L R
  cone : G.Cone
  pure : G.Pure
  neutral : ht.Neutral
  pos (i) : 0 < n i

attribute [instance] Stage.cone Stage.pure

end OAI.NumberTheory.Langlands.LMS

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Box.BoxGlue

/-!
# Box family laws (interface)

See P2 §§20.6–20.9. We only specify rectangular boxes with ordinary
age axes; we do not require the full change to a slit chart.
Tests use nonnegative **continuous** functions on D with compact
support, missing the identity on self edges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

namespace Box

variable {I : Type} [Fintype I] {w : I → ℝ} (B : Box D w)

/-- Rules for inverse images applied to a specified cut. -/
structure Comparison (x : B.L) : Prop where
  mono (p q : Label D I) (hi : p.i = q.i) (hj : p.j = q.j) (hf : p.f ≤ q.f) :
    (B.test p).pre x ≤ (B.test q).pre x
  zero (p : Label D I) (hf : p.f = 0) : (B.test p).pre x = x
  rev (p : Label D I) : (B.test p.rev).pre x = (B.test p).pre x
  add (i j) (f g : D → ℝ) (hf hg hsum) :
    (B.test ⟨i,j,f+g,hsum⟩).pre x =
      (B.test ⟨i,j,f,hf⟩ * B.test ⟨i,j,g,hg⟩).pre x
  /-- Version of triangle comparison sufficient for the triangle inequality
  on measures. The left terms run from `q^n` to `p^n`. -/
  triangle (p q r : Label D I) (hi : p.i = r.i) (hj : p.j = q.i) (hk : q.j = r.j)
    (h : ∀ a ∈ tsupport p.f, ∀ b ∈ tsupport q.f,
      p.f a < r.f (a*b) ∧ q.f b < scale a * r.f (a*b)) (n : ℕ) :
    (⨅ l : Fin (n+1), (B.test p ^ l.val * B.test q ^ (n-l.val)).pre x) ≤
      (B.test r ^ (n+1)).pre x

/-- Transport rule at a change of lifts. Widths scale by `scale (a i)`
in going from `B` to `C`. Only the indicated gap comparisons are
required, not an identification of operators. -/
def LiftLaw {u : I → ℝ} (C : Box D u) (a : I → D) : Prop :=
  let stretch (x : I → ℝ) (i : I) := scale (a i) * x i
  ∀ (l : List (Label D I)) {s t}, UpperEvent s → UpperEvent t →
    gap ((C.tests (l.map (Label.lift a))).img (C.cube.cut s)) (C.cube.cut t) =
      (∏ i, scale (a i)) *
        gap ((B.tests l).img (B.cube.cut (stretch ⁻¹' s))) (B.cube.cut (stretch ⁻¹' t))

/-- Size and triangular shape bounds, slope 1/r and intercept c. -/
structure Size (p : Label D I) (r c : ℝ) : Prop where
  rk_ker (h : c + w p.j / r ≤ w p.i) :
    rk (B.ker p) = rk (⊤ : B.L) / w p.i * ∫ d, p.f d ∂vol
  shape :
    B.ker p ≤ B.cube.cut {x | (-x p.i) + (-x p.j) / r ≤ c + w p.j / r}

end Box

variable (F : BoxFamily D)

/-- Uniform `Size` guarantee with slope 1/r, on profiles supported on K. -/
def BoxFamily.Bound (K : Set D) (r C : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Label D I),
    p.i ≠ p.j → tsupport p.f ⊆ K → ∀ m, (∀ d, p.f d ≤ m) →
      (F.box w hw).Size p r (C*m)

/-- Shortening near identity. `f` is a test away from 1, of depth
greater than c. For g sufficiently thin at 1, the slit for g, through
second age c, is contained in the slit for f. -/
def BoxFamily.Shorten : Prop :=
  ∀ (f : D → ℝ) (hf : NTest univ f), 1 ∉ tsupport f →
    ∀ c, 0 < c → c < (∫ d, f d ∂lam) →
      ∃ U ∈ 𝓝 (1 : D), ∃ δ : ℝ, 0 < δ ∧
        ∀ (g : D → ℝ) (hg : NTest univ g), tsupport g ⊆ U → (∀ d, g d ≤ δ) →
          ∀ {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) (i j : I) (h : i ≠ j),
            (F.box w hw).ker (.edge i j h g hg) ⊓ (F.box w hw).axis j c ≤
              (F.box w hw).ker (.edge i j h f hf)

/-- Box laws used for the local parameters. -/
structure GoodBoxFamily : Prop where
  comparison {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) (s) :
    (F.box w hw).Comparison ((F.box w hw).cube.cut s)
  self {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Label D I) (h : p.i = p.j) :
    (F.box w hw).ker p = (F.box w hw).axis p.i (∫ d, p.f d ∂lam)
  bound (K : Set D) (hK : IsCompact K) (r : ℝ) (hr : 0 < r) (h : ∀ x ∈ K, r < scale x) :
    ∃ C, 0 < C ∧ F.Bound K r C
  bound_slice (hp : 0 < period D) (t r : ℝ) (hr : 0 < r) (h : r ≤ Real.exp t) :
    F.Bound (slice t) r (period D)
  shorten : F.Shorten
  erode {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) (u : I → ℝ) (hu : ∀ j, 0 < u j)
      (i : I) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ w i)
      (hi : u i = b - a) (hj : ∀ j, j ≠ i → u j = w j) :
    Nonempty ((F.box w hw).Erosion (F.box u hu) i a b)
  pad {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (u : I → ℝ) (hu : ∀ i, 0 < u i) (v : J → ℝ) (hv : ∀ j, 0 < v j)
      (w : K → ℝ) (hw : ∀ k, 0 < w k)
      (e : I ↪ K) (f : J ↪ K) (h : Function.Bijective (Sum.elim e f))
      (he : ∀ i, w (e i) = u i) (hf : ∀ j, w (f j) = v j) :
    ∃ P : IndepPair (F.box u hu).L (F.box v hv).L (F.box w hw).L,
      (F.box u hu).Pads (F.box w hw) e P.left ∧
      (F.box v hv).Pads (F.box w hw) f P.right
  lift {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) (u : I → ℝ) (hu : ∀ i, 0 < u i)
      (a : I → D) (ha : ∀ i, u i = scale (a i) * w i) :
    (F.box w hw).LiftLaw (F.box u hu) a
  glue {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    (F.box w hw).Glue

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

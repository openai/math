module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedSystem
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Centroid

/-!
# The center on whole amplification

*Arithmetic estimates* C4, D1; *p-adic Schanuel* end.

* `Centers`: the metric properties of the center on Whole, with
  values in the Hilbert space of centers on Hall. Includes formulas
  for tensor products, repetitions, and identifying centered fixed
  states.
* `Waterline`: harmonicity on W maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole
open Supply OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open scoped RealInnerProductSpace

variable {ι : Type}

section

variable [OperatorBounds] [Stabilize.{1,1}]
  {C : PriceSystem ι} {S : Mask (Safe C.mood)} {L : Nook C S}

section
variable
  {I : L.D → Type 1} {A B : Safe C.mood}

/-- `Repeat x y m u v`: the pair u,v can be obtained by repeating
x,y in m factors on independent supplies. Any parenthesization.
Each time two results are combined we use `tensor` with disjoint
placements. We also allow moving the supply at any point. -/
inductive Repeat (x y : Whole C L I A) :
    ℕ → {J : L.D → Type 1} → {E : Safe C.mood} →
    Whole C L J E → Whole C L J E → Prop where
  | nil {J} : Repeat x y 0 (o C L J unitR) (o C L J unitR)
  | one : Repeat x y 1 x y
  | move {m J E} {u v : Whole C L J E} (p : Repeat x y m u v)
      {K} (f : Rename J K) :
      Repeat x y m ((table C L).move f u) ((table C L).move f v)
  | pair {m n J E K D} {u v : Whole C L J E} {w z : Whole C L K D}
      (p : Repeat x y m u v) (q : Repeat x y n w z)
      {M} {f : Rename J M} {g : Rename K M} (h : Separate f g) :
      Repeat x y (m+n) ((table C L).tensor h u w) ((table C L).tensor h v z)

variable (L)

variable (I) in
/-- Implanting Dome states without any amplification slots. -/
def mount (x : Dome C S A) : Whole C L I A := (table C L).base I x.val

end

variable (L)

structure Centers (d : CentroidCosts.Centroid (Hall C)) where
  cen {I A} : Whole C L I A → d.H
  lip {I A} : LipschitzWith 1 (@cen I A)
  affine {I A} (x y : Whole C L I A) (t : unitInterval) :
    cen (chord x y t) = (1 - (t : ℝ)) • cen x + (t : ℝ) • cen y
  raw {I A} (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)) :
    cen (place C L t x) = d.cen x
  solo (I) {A} (x : Hall C A) : cen (solo C L I x) = d.cen x
  o (I A) : cen (o C L I A) = 0
  move {I J A} (f : Rename I J) (x : Whole C L I A) : cen ((table C L).move f x) = cen x
  focus {I A} (t : Tray L.reg I) (x : Whole C L t.Rest (A ◇ t.reg)) :
    cen ((table C L).focus t x) = cen x
  gate {I A B} (g : A ⇝ B) (x : Whole C L I A) : cen ((table C L).gate g x) = cen x
  tensor {I J K} {f : Rename I K} {g : Rename J K} (h : Separate f g)
      {A B} (x : Whole C L I A) (y : Whole C L J B) :
    cen ((table C L).tensor h x y) = cen x + cen y
  dist_tensor {I J K} {f : Rename I K} {g : Rename J K} (h : Separate f g)
      {A B} (x y : Whole C L I A) (u v : Whole C L J B) :
    dist ((table C L).tensor h x u) ((table C L).tensor h y v) ^ 2 =
      dist x y ^ 2 + dist u v ^ 2 + 2 * ⟪cen x - cen y, cen u - cen v⟫

variable {L} {d : CentroidCosts.Centroid (Hall C)}

structure Centering (p : Centers L d) : Prop where
  zero_closed (I A) : IsClosed {x : Whole C L I A | p.cen x = 0}
  zero_convex (I A) : Geoconvex {x : Whole C L I A | p.cen x = 0}
  centered_tensor {I J K} {f : Rename I K} {g : Rename J K} (h : Separate f g)
      {A B} {x : Whole C L I A} {y : Whole C L J B}
      (hx : p.cen x = 0) (hy : p.cen y = 0) :
    p.cen ((table C L).tensor h x y) = 0
  balanced_tensor {I J K} {f : Rename I K} {g : Rename J K} (h : Separate f g)
      {A B} {x y : Whole C L I A} {u v : Whole C L J B}
      (cond : p.cen x = p.cen y ∨ p.cen u = p.cen v) :
    dist ((table C L).tensor h x u) ((table C L).tensor h y v) ^ 2 =
      dist x y ^ 2 + dist u v ^ 2
  dome {I} [∀ d, Infinite (I d)] {A} (x : Whole C L I A) :
    ((table C L).Fixed x ∧ p.cen x = 0) ↔ x ∈ Set.range (mount L I)
  dome_iso (I A) : Isometry (mount L I (A := A))
  split (I : L.D → Type 1) [∀ d, Infinite (I d)] : ∃ f g : Rename I I, Separate f g
  can_repeat_same {I} [∀ d, Infinite (I d)] {A} (x y : Whole C L I A) (m : ℕ) :
    ∃ E, ∃ u v : Whole C L I E, Repeat x y m u v
  can_repeat {I A} (x y : Whole C L I A) (m : ℕ) :
    ∃ J E, ∃ u v : Whole C L J E, Repeat x y m u v
  repetitions {I A} {x y : Whole C L I A}
      {m : ℕ} {J E} {u v : Whole C L J E} (h : Repeat x y m u v) :
    p.cen u = (m : ℝ) • p.cen x ∧ p.cen v = (m : ℝ) • p.cen y ∧
    dist u v ^ 2 = (m : ℝ) * dist x y ^ 2 +
      m * ((m : ℝ) - 1) * ‖p.cen x - p.cen y‖ ^ 2
  grow {I A} {x y : Whole C L I A} (hne : p.cen x ≠ p.cen y) (M : ℝ) :
    ∃ N, ∀ m : ℕ, N ≤ m → ∀ {J E} {u v : Whole C L J E}, Repeat x y m u v →
      M ≤ dist u v ^ 2 / m

end

def Bar : Prop :=
  ∃ (_ : OperatorBounds) (_ : Stabilize.{1,1}),
    ∀ {ι : Type} (C : PriceSystem ι), ∃ d : CentroidCosts.Centroid (Hall C),
      ∀ {S : Mask (Safe C.mood)} (L : Nook C S), ∃ p : Centers L d, Centering p

open SurfaceEnergy SurfaceMetric Presentation ThermalPrice

/-- W properties of center. We include also the test used in proving
harmonicity in C4 (both subharmonicity and the stated rewriting
by distance squared minus a constant). -/
structure Waterline [InterpolationSystem] {b : ChargeScale ι} {s : ι → Side} {e : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    {L : Nook (.arch b s e) S} {d : CentroidCosts.Centroid (Hall (.arch b s e))} (p : Centers L d) : Prop where
  w_closed (I A) : WClosed {x : Whole (.arch b s e) L I A | p.cen x = 0}
  harmonic {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
      {I A} {f : T → Whole (.arch b s e) L I A} {U} (hf : WeakHarmonic f U) (t : Tile T) :
    InnerProductSpace.HarmonicOnNhd (p.cen ∘ f ∘ t) (interior (t.source ∩ t ⁻¹' U))
  test {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
      {I A} {f : T → Whole (.arch b s e) L I A} {U} (hf : WeakHarmonic f U) (z : Whole (.arch b s e) L I A)
      {J B} (x y : Whole (.arch b s e) L J B) (n : ℕ) :
    let score t := dist (f t) z ^ 2 +
      (2 * (n : ℝ)) * ⟪p.cen (f t) - p.cen z, p.cen x - p.cen y⟫
    SH score U ∧
    ∀ {K E} {u v : Whole (.arch b s e) L K E}, Repeat x y n u v →
      ∀ {P} {a : Rename I P} {c : Rename K P} (h : Separate a c) (t : T),
        score t = dist ((table (.arch b s e) L).tensor h (f t) u)
          ((table (.arch b s e) L).tensor h z v) ^ 2 - dist u v ^ 2

def CenterClaim : Prop :=
  Bar ∧ ∃ _ : InterpolationSystem,
    ∀ {ι : Type} {b : ChargeScale ι} {s : ι → Side} {e : ∀ i, Thermal (b.t i)}
      {S : Mask (Safe b.arch)} [Mask.Full S]
      {L : Nook (.arch b s e) S} {d : CentroidCosts.Centroid (Hall (.arch b s e))}
      {p : Centers L d}, Centering p → Waterline p

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole

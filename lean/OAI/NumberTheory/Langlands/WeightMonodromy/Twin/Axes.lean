module

public import OAI.Geometry.Langlands.Frame

import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Two-register geometry of opposite frames

Core geometry for J-shear and Gram. Using two registers (indexed by Bool),
we have a low and a high scaled barycenter `C i`, `D i` for each register;
`both C`, `both D` are respectively their cone sums. We work directly with
these sums; unlike the manuscript there is no need for a combined frame or
two-register prefix arguments.

* `combine`: recovery for combined cone sums, against full reading on both
  registers. This also gives `⟨C₁,C₂⟩ ≥ 0`, though there is no shared space
  comparing low-low frames blockwise. `fix` applies e.g. to diagonal scalar
  shears on the second register.
* `Axes`: two perpendicular lines with negative directions `C i` and
  positive directions `L i` (reading a chosen color in register i).
* `Slider`: a point `x` that translates along the combined line to a point
  `r`. We can use `x = C₁` to get `r = L₂`.
* `pad`: rule out unequal ranks from single-register recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open Geometry.Langlands Langlands

variable {X : Type*} [MetricSpace X] [Zero X]

def both (p : Bool → X) : X := coneAdd (p false) (p true)

structure Axes (C L : Bool → X) : Prop where
  opp i : ConeOpposite (C i) (L i)
  cross (i j) : i ≠ j → 0 ≤ pairing (C i) (L j)
  neg : 0 ≤ pairing (C false) (C true)
  pos : 0 ≤ pairing (L false) (L true)

structure Slider (C L x r : X) : Prop where
  par : ConeParallel L C x
  add : coneAdd x L = r

variable [CAT0Cone X] {C D L J : Bool → X} {a b : ℝ} {F N : X}

lemma both_pair_nonneg {z : X} (h : ∀ i, 0 ≤ pairing (C i) z) :
    0 ≤ pairing (both C) z :=
  (add_nonneg (h _) (h _)).trans (pairing_coneAdd_ge ..)

lemma both_pair_both_nonneg (h : ∀ i j, 0 ≤ pairing (C i) (D j)) :
    0 ≤ pairing (both C) (both D) := by
  apply both_pair_nonneg
  intro i
  rw [pairing_comm]
  apply both_pair_nonneg; intro j; rw [pairing_comm]; exact h i j

lemma both_bound (h : ∀ i, FrameBound (C i) N a)
    {L : X} (ho : ConeOpposite (C true) L) (hx : 0 ≤ pairing (C false) L) :
    FrameBound (both C) N (a + a) where
  energy := by
    rw [both, pairing_coneAdd_self]
    linarith [(h true).energy, (h false).energy, ho.sum_le (C false)]
  lower := (add_le_add (h _).lower (h _).lower).trans (pairing_coneAdd_ge ..)

lemma combine (h : ConeOpposite F N)
    (e : pairing F F = a + a + (b + b))
    (hc : ∀ i, FrameBound (C i) N a)
    (hd : ∀ i, FrameBound (D i) F b)
    (hx : ∀ i j, 0 ≤ pairing (C i) (D j))
    (ho : ∀ i, ConeOpposite (C i) (L i))
    (hc' : ∀ i j, i ≠ j → 0 ≤ pairing (C i) (L j))
    (hl : 0 ≤ pairing (L false) (L true))
    {J : X} (hj : ConeOpposite (D true) J)
    (hd' : 0 ≤ pairing (D false) J) :
    FrameRecovery (both C) (both D) F N (a+a) (b+b) ∧ Axes C L := by
  have q : FrameRecovery (both C) (both D) F N (a+a) (b+b) :=
    ⟨h, e, both_bound hc (ho true) (hc' _ _ (by decide)), both_bound hd hj hd',
      both_pair_both_nonneg hx⟩
  refine ⟨q, ho, hc', ?_, hl⟩
  have p := q.energy
  rw [both, pairing_coneAdd_self] at p
  linarith [(hc false).energy, (hc true).energy]

lemma fix (h : FrameRecovery (both C) (both D) F N a b)
    {S : X → X} (hS : Isometry S) (h0 : S 0 = 0) (hN : S N = N)
    (hx : ∀ i j, 0 ≤ pairing (C i) (S (D j))) :
    S (both C) = both C := by
  have t : 0 ≤ pairing (S (both D)) (both C) := by
    rw [both, hS.coneAdd h0, pairing_comm]
    exact both_pair_both_nonneg (D := S ∘ D) hx
  have hpair : a ≤ pairing (S (both C)) (both C) := by
    calc
      _ ≤ pairing (S (both D)) (both C) + pairing N (both C) := by
        rw [pairing_comm N, h.pair_CN]; linarith
      _ ≤ pairing (coneAdd (S (both D)) N) (both C) := pairing_coneAdd_ge ..
      _ = _ := by rw [← hN, ← hS.coneAdd h0, h.symm.add]
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, hS.pairing h0, h.energy]
  linarith

namespace Axes

lemma parallel (h : Axes C L) : ConeParallel (C true) (L true) (C false) :=
  ⟨h.opp true, le_antisymm ((h.opp true).sum_le _)
    (add_nonneg h.neg (h.cross _ _ (by decide)))⟩

lemma opposite (h : Axes C L) : ConeOpposite (both C) (both L) := by
  have e : ConeParallel (C true) (L true) (L false) := by
    refine ⟨h.opp true, le_antisymm ((h.opp true).sum_le _) ?_⟩
    rw [pairing_comm]
    exact add_nonneg (h.cross _ _ (by decide)) h.pos
  have ht : ConeParallel (C true) (L true) (both C) := h.parallel.translate
  have a := (ht.symm.flat e.symm).swap_right
  show coneAdd (both C) (coneAdd (L false) (L true)) = _
  rw [coneAdd_comm (L false), ← a.assoc, both, h.parallel.cancel]
  exact h.opp false

lemma slider (h : Axes C L) : Slider (both C) (both L) (C false) (L true) :=
  let t := frame_translate h.opposite rfl rfl (h.opp false) h.neg
    (h.cross _ _ (by decide)) h.pos
  ⟨t.1.symm, t.2⟩

lemma map {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
    (h : Axes C L) {g : X → Y} (hg : ConeContraction g)
    (hr : ∀ x, dist (g x) 0 = dist x 0)
    (ho : ∀ i, ConeOpposite (g (C i)) (g (L i))) :
    Axes (g ∘ C) (g ∘ L) ∧ g (both C) = both (g ∘ C) := by
  refine ⟨⟨ho, fun i j e ↦ (h.cross i j e).trans (hg.pairing_le (hr _) _),
    h.neg.trans (hg.pairing_le (hr _) _), h.pos.trans (hg.pairing_le (hr _) _)⟩, ?_⟩
  apply hg.map_translate h.parallel
  rw [(ho true).dist_eq, (h.opp true).dist_eq, hr]

end Axes

section Slider

variable {c ℓ x y r s : X}

lemma Slider.dist (hx : Slider c ℓ x r) (hy : Slider c ℓ y s) :
    dist r s = dist x y := by
  rw [← hx.add, ← hy.add]
  exact (hx.par.flat hy.par).dist_coneAdd

lemma Slider.fixed (hx : Slider c ℓ x r) {S : X → X} (hS : Isometry S) (h0 : S 0 = 0)
    (hc : S c = c) (hl : S ℓ = ℓ) :
    Slider c ℓ (S x) (S r) := by
  have hp := (hS.coneContraction h0).map_parallel hx.par (hS.dist_eq _ _)
  rw [hl, hc] at hp
  exact ⟨hp, by rw [← hx.add, hS.coneAdd h0, hl]⟩

lemma Slider.interp (hx : Slider c ℓ x r) (hy : Slider c ℓ y s)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Slider c ℓ (interp x y t) (interp r s t) := by
  refine ⟨hx.par.opp.parallel_cone.geoConvex hx.par hy.par ht ht', ?_⟩
  rw [← hx.add, ← hy.add]
  exact map_interp_of_dist_eq (f := fun z ↦ coneAdd z ℓ)
    (fun x y ↦ by simpa using dist_coneAdd_le x ℓ y ℓ)
    (hx.par.flat hy.par).dist_coneAdd t

end Slider

/-- If a (positive) dummy direction pairs nonnegatively with the low side,
and its negative with the high side, then it cannot be a nontrivial
summand of F. -/
lemma pad {c d v w : X} (h : FrameRecovery c d F N a b)
    (ho : ConeOpposite v w) (hl : 0 ≤ pairing c v) (hh : 0 ≤ pairing d w) :
    pairing F v ≤ 0 := by
  have hi := pairing_coneAdd_ge c F v
  rw [h.add] at hi
  linarith [ho.sum_le d]

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin

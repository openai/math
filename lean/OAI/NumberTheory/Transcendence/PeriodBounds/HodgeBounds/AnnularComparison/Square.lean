module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Focus
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Through the square

*Arithmetic estimates* H3d rectangle. Also quantitative swap when errors measured
in distance directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

open Real Equiv
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

universe u

variable {ι : Type} {m : ValuedScale ι}
  {M E S : Safe m} {X : Safe m → Type u} [Wires X]

open AdmissibleGate.PermTrace in
lemma post_operand (g : ∀ i, Perm (M i))
    (y : X M) (a b : X E) (r s : X S) :
    run (AdmissibleGate.perm (X := page M E S) (Y := page M E S)
        (fun i => post (g i) true)) (operand y a r ⊠ b ⊠ s) =
      operand (run (AdmissibleGate.perm g) y) b s ⊠ a ⊠ r := by
  have gateEq : AdmissibleGate.perm (X := page M E S) (Y := page M E S)
      (fun i => post (g i) true) =
      ((assocG ⨷ idG) : page M E S ⇝ _) ⨟ assocG ⨟ ((AdmissibleGate.perm g : M ⇝ M) ⨷ swapG) ⨟ invG assocG ⨟
        (invG assocG ⨷ idG) := by
    simp only [perm_idG, perm_assocG, perm_swapG, perm_invG, perm_par, perm_seq]
    exact perm_ext (fun _ _ => rfl)
  rw [gateEq, operand, operand, run_seq, run_par, run_assoc, run_id, run_seq, run_assoc,
    run_seq, run_par, run_swap, run_seq, run_inv_assoc, run_par, run_inv_assoc, run_id]

open AdmissibleGate.PermTrace in
lemma pre_operand (y : X M) (a b : X E) (r s : X S) :
    run (AdmissibleGate.perm (X := page M E S) (Y := page M E S)
        (fun _ => pre true)) (operand y a r ⊠ b ⊠ s) =
      operand y b s ⊠ a ⊠ r := by
  have := post_operand (fun _ => .refl _) y a b r s
  rw [← perm_idG, run_id] at this
  exact this

lemma output_false (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (bm : X M) (x xh xj : X E) (s : X S) :
    output u g bm x xh xj s false = run u (operand bm x s) ⊠ xj ⊠ s := by
  rw [output, gate_false, input, run_par, run_id]; rfl

lemma output_true (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (bm : X M) (x xh xj : X E) (s : X S) :
    output u g bm x xh xj s true =
      run (AdmissibleGate.perm (fun i => post (g i) true)) (run u (operand bm x s) ⊠ xh ⊠ s) := by
  rw [output, gate, input, run_seq, run_seq, pre_operand, run_par, run_id]; rfl

lemma back_operand (g : ∀ i, Perm (M i))
    (y : X M) (a b : X E) (r s : X S) :
    run (invG (AdmissibleGate.perm (X := page M E S) (Y := page M E S)
        (fun i => post (g i) true))) (operand y a r ⊠ b ⊠ s) =
      operand (run (invG (AdmissibleGate.perm g)) y) b s ⊠ a ⊠ r := by
  apply run_injective (AdmissibleGate.perm (X := page M E S) (Y := page M E S)
    (fun i => post (g i) true))
  rw [run_inv', post_operand, run_inv']

variable [∀ A, MetricSpace (X A)]

lemma square.move {N : Safe m} {bm y : X M} {be x : X E} {s : X S} {w ε}
    (h : square bm y be x s w ε)
    (f : X M → X N) (e : X (ax M E S) → X (ax N E S))
    (ie : Isometry e)
    (he : ∀ z a, e (operand z a s) = operand (f z) a s) :
    square (f bm) (f y) be x s (e w) ε := by
  unfold square
  rw [← he, ← he, ← he, ie.dist_eq, ie.dist_eq, ie.dist_eq]
  exact h

variable [IsometricGates X] [∀ A, Space (X A)]

variable {bm y bm' y' : X M} {be x : X E} {s : X S}
    {w w' : X (ax M E S)} {ε H J : ℝ}

/-- Quantitative Pythagorean swap, errors measured in distance. -/
lemma metric_swap (u : ax M E S ⇝ ax M E S)
    (he : 0 ≤ ε) (hx : Balanced be x)
    (hb : shift u bm be s ≤ ε)
    (hp : shift u y x s ≤ ε)
    (hs : √2 * dist be x ≤ shift u bm x s + ε) :
    dist be x ≤ dist bm y + 8 * ε := by
  let b := operand bm be s
  let p := operand y x s
  let e := operand bm x s
  have h₁ : dist b e = dist be x := by
    unfold b e
    rw [operand, operand, dist_pack_right, dist_pack_left]
  have h₂ : dist e p = dist bm y := by
    unfold e p
    rw [operand, operand, dist_pack_right, dist_pack_right]
  rw [← h₁, ← h₂]
  refine swap_bound (u := run u e) he ?_ ?_ ?_ ?_
  · rw [h₁, h₂, add_comm]
    exact operand_sq bm y hx s
  · apply (dist_triangle _ (run u b) _).trans
    rw [dist_run, add_comm]
    exact add_le_add le_rfl hb
  · apply (dist_triangle _ (run u p) _).trans
    rw [dist_run, dist_comm p e, add_comm]
    exact add_le_add le_rfl hp
  · rw [h₁]
    exact hs

omit [∀ A, Space (X A)] in
/-- Metric calibration creates a near-square. -/
lemma metric_square (u : ax M E S ⇝ ax M E S)
    (he : 0 ≤ ε) (hD : dist bm y ≤ dist be x + ε)
    (hb : shift u bm be s ≤ ε)
    (hp : shift u y x s ≤ ε)
    (hs : √2 * dist be x ≤ shift u bm x s + ε) :
    square bm y be x s (run u (operand bm x s)) ε := by
  refine ⟨he, ?_, ?_, hs⟩
  · apply (dist_triangle _ (run u (operand bm be s)) _).trans
    rw [dist_run]
    refine (add_le_add_left hb _).trans ?_
    rw [operand, operand, dist_pack_right, dist_pack_left]
    linarith
  · apply (dist_triangle _ (run u (operand y x s)) _).trans
    rw [dist_run]
    refine (add_le_add_left hp _).trans ?_
    rw [operand, operand, dist_pack_right, dist_pack_right, dist_comm y bm]
    linarith

variable {x : ℝ → X E}

private def viewport (p : Safe m) (hx : Straight x) (s : X S) :
    Screen (X p) (X (p ◇ E ◇ S)) where
  pt z t := z ⊠ x t ⊠ s
  speed := dist (x 0) (x 1)
  nonneg := dist_nonneg
  sq z y t r := by
    have h := hx.balanced t.coe_nonneg r.coe_nonneg
    refine ((h.pack (.refl s)).sq_pack_right z y).trans ?_
    rw [dist_pack_right, hx.dist_eq t.coe_nonneg r.coe_nonneg, mul_pow, sq_abs]

variable [∀ A, CompleteSpace (X A)]

lemma square.view (hx : Straight x)
    (h : square bm y (x 0) (x 1) s w ε) :
    View (axScreen M hx s) bm y w (blur (dist (x 0) (x 1)) ε / 3) :=
  Screen.view (R := axScreen M hx s) h

/-- Apply the rectangle bound twice; `back` reorders
to the second square's coordinates (and allows translation by `f`). -/
lemma square.two (hx : Straight x)
    (h : square bm y (x 0) (x 1) s w ε)
    (h' : square bm' y' (x 0) (x 1) s w' ε)
    (back : X (page M E S) → X (page M E S)) (f : X M → X M)
    (iso : Isometry back)
    (haf : ∀ z a b, back (operand z a s ⊠ b ⊠ s) =
      operand (f z) b s ⊠ a ⊠ s)
    (hH : 2 ≤ H) (hJ : 2 ≤ J) :
    let a := dist (x 0) (x 1)
    Focus H J a (dist (f y) y') (blur a ε)
      (dist (back (w ⊠ x J ⊠ s)) (w' ⊠ x H ⊠ s)) := by
  let R := viewport (ax M E S) hx s
  have near : R.near (operand (f bm) (x J) s) (operand (f y) (x J) s)
      (back (w ⊠ x J ⊠ s)) ε := by
    unfold Screen.near
    dsimp only [R, viewport]
    rw [← haf, ← haf, ← haf, iso.dist_eq, iso.dist_eq, iso.dist_eq,
      dist_pack_right, dist_pack_right, dist_pack_right]
    exact h
  refine Single.combine hH hJ (blur_nonneg ..) dist_nonneg
    ((Screen.view near).single w' ⟨H, by linarith⟩ hH) ?_
  rw [dist_comm (f y), dist_comm _ w']
  exact (h'.view hx).single (f y) ⟨J, by linarith⟩ hJ

lemma square.outputs (hx : Straight x)
    (u v : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (h : square bm y (x 0) (x 1) s (run u (operand bm (x 1) s)) ε)
    (h' : square bm y (x 0) (x 1) s (run v (operand bm (x 1) s)) ε)
    (hH : 2 ≤ H) (hJ : 2 ≤ J) :
    let a := dist (x 0) (x 1)
    Focus H J a (dist y (run (AdmissibleGate.perm g) y)) (blur a ε)
      (dist (output u g bm (x 1) (x H) (x J) s false)
        (output v g bm (x 1) (x H) (x J) s true)) := by
  let T : page M E S ⇝ page M E S := AdmissibleGate.perm (fun i => post (g i) true)
  let G : M ⇝ M := AdmissibleGate.perm g
  rw [output_false, output_true, ← dist_run (invG G) y, run_inv,
    ← dist_run (invG T) (_ ⊠ _), run_inv]
  exact h.two hx h' (run (invG T)) (run (invG G)) (isometry_run _)
    (fun _ _ _ => back_operand ..) hH hJ

lemma square.distance (hx : Straight x)
    (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (h : square bm y (x 0) (x 1) s (run u (operand bm (x 1) s)) ε)
    (hH : 2 ≤ H) (hJ : 2 ≤ J) :
    Focus H J (dist (x 0) (x 1)) (dist y (run (AdmissibleGate.perm g) y))
      (blur (dist (x 0) (x 1)) ε)
      (Rect.distance u g bm (x 1) (x H) (x J) s) :=
  h.outputs hx u u g h hH hJ

theorem frameTheory : FrameTheory.{u} := by
  refine ⟨fun _ _ _ _ _ h => Screen.view h, extraction, ?_⟩
  intro ι m X _ _ _ _ _ M E S
  exact {
    move f e ie _ _ _ _ _ he _ _ h := h.move f e ie he
    spectator d := by
      refine ⟨(isometry_run _).comp (isometry_pack_left _), fun _ _ _ => ?_⟩
      rw [prepend, operand, operand, run_seq, run_inv_assoc, run_par, run_inv_assoc, run_id]
    one hx _ _ _ _ _ h := h.view hx
    two hx _ _ _ _ _ _ _ _ h h' b f i e _ _ := h.two hx h' b f i e
    outputs _ _ _ _ _ _ _ := ⟨output_false .., output_true ..⟩
    post_operand := post_operand
    pair hx u g _ _ _ _ h _ _ hH hJ := h.distance hx u g hH hJ }

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

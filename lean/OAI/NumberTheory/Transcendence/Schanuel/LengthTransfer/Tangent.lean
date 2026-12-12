module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Tangent displacement at one scale

Near-invariance along a chord and approximate symmetries of the factors bound the
difference between their distances to the basepoint.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT
open scoped unitInterval

namespace StateSpace

variable {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]

lemma displacement_add (f g : X → Y) (x : A X) (y : A Y) :
    displacement (fun a => f a + g a) x y ≤
      displacement f x y + displacement g x y := by
  have h : shear (fun a => f a + g a) =
      (shear f ⨟ shear g : X × Y ⇝ X × Y) := Equiv.ext fun p => by
    change (p.1, p.2 - (f p.1 + g p.1)) = (p.1, p.2 - f p.1 - g p.1)
    rw [sub_add_eq_sub_sub]
  unfold displacement
  rw [h, run_seq]
  exact (dist_triangle _ (run (shear g) (x ⊠ y)) _).trans_eq (by rw [dist_run])

lemma displacement_run_target (f : X → Y) (g : Y ≃+ Z) (x : A X) (y : A Y) :
    displacement (fun a => g (f a)) x (run g.toEquiv y) = displacement f x y := by
  have h : (idG ⨷ g.toEquiv ⨟ shear (fun a => g (f a)) : X × Y ⇝ X × Z) =
      shear f ⨟ idG ⨷ g.toEquiv := Equiv.ext fun p => by
    change (p.1, g p.2 - g (f p.1)) = (p.1, g (p.2 - f p.1))
    rw [map_sub]
  have p : x ⊠ run g.toEquiv y = run (idG ⨷ g.toEquiv) (x ⊠ y) := by
    rw [run_par, run_id]
  unfold displacement
  rw [p, ← run_seq, h, run_seq, dist_run]

lemma displacement_run_source {W : Type} (f : X → Y) (e : W ≃ X)
    (x : A W) (y : A Y) :
    displacement f (run e x) y = displacement (fun a => f (e a)) x y := by
  have h : (e ⨷ idG ⨟ shear f : W × Y ⇝ X × Y) =
      shear (fun a => f (e a)) ⨟ e ⨷ idG := Equiv.ext fun _ => rfl
  have p : run e x ⊠ y = run (e ⨷ idG) (x ⊠ y) := by
    rw [run_par, run_id]
  unfold displacement
  rw [p, ← run_seq, h, run_seq, dist_run]

lemma displacement_run {W : Type} (f : X → Y) (g : W → Z)
    (e : X ≃ W) (d : Y ≃+ Z) (h : ∀ z, d (f z) = g (e z)) (x : A X) (y : A Y) :
    displacement g (run e x) (run d.toEquiv y) = displacement f x y := by
  rw [displacement_run_source, ← funext h, displacement_run_target]

lemma displacement_weaken_target₁ (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
    displacement (fun a => (f a, 0)) x (y ⊠ z) = displacement f x y := by
  have h : (assocG ⨟ shear (fun a => (f a, 0)) : (X × Y) × Z ⇝ X × Y × Z) =
      shear f ⨷ idG ⨟ assocG := Equiv.ext fun p => by
    change (p.1.1, p.1.2 - f p.1.1, p.2 - 0) = (p.1.1, p.1.2 - f p.1.1, p.2)
    rw [sub_zero]
  unfold displacement
  rw [← run_assoc x y z, ← run_seq, h, run_seq, dist_run, run_par, run_id, dist_pack_right]

lemma displacement_weaken_target₂ (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
    displacement (fun a => (0, f a)) x (y ⊠ z) = displacement f x z := by
  rw [← displacement_run_target _ AddEquiv.prodComm]
  change displacement (fun a => (f a, 0)) x (run swapG (y ⊠ z)) = _
  rw [run_swap, displacement_weaken_target₁]

lemma displacement_le_lipschitz_target (f : X → Y) (x : A X) (y y' : A Y) :
    displacement f x y ≤ displacement f x y' + 2 * dist y' y := by
  unfold displacement
  refine (dist_triangle4 _ (run (shear f) (x ⊠ y')) (x ⊠ y') _).trans_eq ?_
  rw [dist_run, dist_pack_left, dist_pack_left, dist_comm y y', two_mul,
    add_left_comm, add_assoc]

lemma displacement_contract [Alphabet X] [Alphabet Y] (f : X → Y)
    (x : A X) (y : A Y) (s : ℝ) (t : I) :
    displacement f (chord (A.anchor X s) x t) (chord (A.anchor Y s) y t) ≤
      t * displacement f x y := by
  unfold displacement
  rw [← chord_pack, ← anchor_prod, run_chord, run_anchor]
  exact dist_chord_tip ..

end StateSpace

namespace LengthTransfer

open StateSpace

variable {A : StateSpace} {X Y : Type}

/-- Bound the displacement of some positive fraction of the chord by that fraction times any
number greater than `r`. No tangent space or fixed point hypothesis is needed. -/
def TangentBound (o p : A X) (M : X ⇝ X) (r : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ t : I, 0 < (t:ℝ) ∧
    dist (run M (chord o p t)) (chord o p t) ≤ t * (r + ε)

lemma TangentBound.run {o p : A X} {M : X ⇝ X} {N : Y ⇝ Y} {r : ℝ}
    (h : TangentBound o p M r) (e : X ⇝ Y) (he : e ⨟ N = M ⨟ e) :
    TangentBound (run e o) (run e p) N r := by
  intro ε hε
  obtain ⟨t, ht, hi⟩ := h ε hε
  refine ⟨t, ht, ?_⟩
  rwa [← run_chord, ← run_seq, he, run_seq, dist_run]

variable [AddCommGroup X]

/-- Decompose the cross shear into a self shear and a conjugate of another self shear. The
estimate uses one source and two target factors. -/
private lemma displacement_cross {M : X × X ≃+ X × X}
    {a b c : X → X × X} (h : ∀ z, M (a z) + b z = c z)
    (x : A X) (p : A (X × X)) :
    displacement c x p ≤
      displacement a x p + 2 * dist (run M.toEquiv p) p + displacement b x p := by
  rw [← funext h]
  refine (displacement_add _ _ x p).trans (add_le_add ?_ le_rfl)
  exact (displacement_le_lipschitz_target (fun z => M (a z)) x p (run M.toEquiv p)).trans_eq
    (by rw [displacement_run_target])

variable {M : X × X ≃+ X × X} {a₁ b₁ a₂ b₂ : X → X}

lemma dist_le_shear [Facts] (x y : A X)
    (h₁ : ∀ z, M (a₁ z, 0) + (b₁ z, 0) = (0, z))
    (h₂ : ∀ z, M (0, a₂ z) + (0, b₂ z) = (z, 0)) :
    dist x y ≤ 6 * dist (run M.toEquiv (x ⊠ y)) (x ⊠ y) +
      2 * (displacement a₁ x x + displacement b₁ x x) +
      (displacement a₂ y y + displacement b₂ y y) := by
  have hh₁ := displacement_cross (a := fun z => (a₁ z, 0)) (b := fun z => (b₁ z, 0))
    (c := fun z => (0, id z)) h₁ x (x ⊠ y)
  have hh₂ := displacement_cross (a := fun z => (0, a₂ z)) (b := fun z => (0, b₂ z))
    (c := fun z => (id z, 0)) h₂ y (x ⊠ y)
  simp only [displacement_weaken_target₁, displacement_weaken_target₂] at hh₁ hh₂
  linear_combination dist_le_displacement x y + 2 * hh₁ + hh₂

/-- A tangent bound and bounds on the displacements of four self shears control the
difference between radial lengths. -/
lemma TangentBound.le [Facts] [Alphabet X] {x y : A X} {s r : ℝ}
    (h : TangentBound (A.anchor (X × X) s) (x ⊠ y) M.toEquiv r)
    (h₁ : ∀ z, M (a₁ z, 0) + (b₁ z, 0) = (0, z))
    (h₂ : ∀ z, M (0, a₂ z) + (0, b₂ z) = (z, 0)) :
    |dist (A.anchor X s) x - dist (A.anchor X s) y| ≤
      6 * r + 2 * (displacement a₁ x x + displacement b₁ x x) +
        (displacement a₂ y y + displacement b₂ y y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, hd⟩ := h (ε / 6) (by positivity)
  rw [anchor_prod, chord_pack _ x _ y] at hd
  apply le_of_mul_le_mul_left _ ht
  conv_lhs => arg 1; rw [← abs_of_pos ht]
  rw [← abs_mul, mul_sub, ← dist_chord_left, ← dist_chord_left]
  refine (abs_dist_sub_le ..).trans ((dist_le_shear _ _ h₁ h₂).trans ?_)
  linear_combination 6 * hd +
    2 * displacement_contract a₁ x x s t + 2 * displacement_contract b₁ x x s t +
    displacement_contract a₂ y y s t + displacement_contract b₂ y y s t

end LengthTransfer

end OAI.NumberTheory.Transcendence.Schanuel

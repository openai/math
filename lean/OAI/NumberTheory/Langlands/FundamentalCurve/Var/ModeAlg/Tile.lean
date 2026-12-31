module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Jewel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Peel
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process

/-!
# Tile algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
variable (M : ModeAlg) {ι κ : Type} (r : M.Sq Unit)

lemma tile_apply [DecidableEq ι] (i j : ι) :
    M.tile ι r i j = if i = j then r () () else 0 := by
  by_cases h : i = j <;> simp [tile, h]

lemma tile_unit : M.tile Unit r = r := Matrix.ext fun () () => by simp [tile]

lemma tile_sum :
    M.tile (ι ⊕ κ) r = M.attach (M.tile ι r) 0 (M.tile κ r) := by
  classical
  rw [M.attach_zero_block]
  ext (_|_) (_|_) : 1 <;> simp [tile_apply]

lemma tile_submatrix {f : κ → ι} (hf : Function.Injective f) :
    (M.tile ι r).submatrix f f = M.tile κ r := by
  classical
  exact Matrix.ext fun i j => by simp [tile_apply, hf.eq_iff]

lemma tile_scalar (s : ℝ) :
    M.tile ι (s • M.eye _) = s • M.eye _ := by
  classical
  exact Matrix.ext fun i j => by simp [tile_apply, eye_apply, smul_ite]

variable {M r}
namespace PD
variable (ι) [Fintype ι]

private lemma tile_all (h : M.PD r) :
    M.PD (M.tile ι r) ∧
      M.det (M.tile ι r) = M.det r ^ Fintype.card ι ∧
      M.inv (M.tile ι r) = M.tile ι (M.inv r) := by
  induction n : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp n
    exact ⟨M.pd_of_isEmpty _, by rw [M.det_empty_idx, pow_zero], Subsingleton.elim ..⟩
  | succ k ih =>
    let e : ι ≃ Fin k ⊕ Unit := Fintype.equivOfCardEq (by simp [n])
    obtain ⟨hp,hd,hi⟩ := ih (Fin k) (Fintype.card_fin k)
    rw [← M.tile_submatrix r e.injective, M.pd_submatrix_equiv,
      M.det_submatrix_equiv, M.inv_submatrix_equiv, ← M.tile_submatrix (M.inv r) e.injective,
      M.tile_sum, M.tile_unit, hp.inv_attach_zero h, hp.det_attach_zero h,
      hi, hd, M.tile_sum, M.tile_unit, pow_succ]
    exact ⟨hp.attach_zero h,rfl,rfl⟩

lemma tile (h : M.PD r) : M.PD (M.tile ι r) := (tile_all _ h).1

lemma det_tile (h : M.PD r) : M.det (M.tile ι r) = M.det r ^ Fintype.card ι :=
  (tile_all _ h).2.1

lemma inv_tile (h : M.PD r) : M.inv (M.tile ι r) = M.tile ι (M.inv r) :=
  (tile_all _ h).2.2

end PD

variable [Fintype ι] [Fintype κ]

variable {τ : Type}

lemma PD.inv_submatrix_of_support {D : M.Sq ι} (h : M.PD D)
    {e : κ → ι} (he : Function.Injective e) (f : τ → κ)
    (hs : ∀ i, i ∉ Set.range e → ∀ j, M.inv D i (e (f j)) = 0) :
    (M.inv (D.submatrix e e)).submatrix id f =
      (M.inv D).submatrix e (e ∘ f) := by
  let B := (M.inv D).submatrix e (e ∘ f)
  have ht : D.submatrix e e * B = (D * M.inv D).submatrix e (e ∘ f) := by
    ext i j : 1
    rw [submatrix_apply, mul_apply, mul_apply]
    refine Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)
    intro k hk
    rw [Function.comp_apply, hs k hk j, mul_zero]
  rw [h.mul_inv_eye] at ht
  change _ = ((M.eye ι).submatrix e e).submatrix id f at ht
  rw [M.eye_submatrix he] at ht
  calc _ = M.inv (D.submatrix e e) * (M.eye κ).submatrix id f := by
           change _ = (_ * M.eye κ).submatrix id f
           rw [M.mul_eye]
       _ = _ := by rw [← ht, ← Matrix.mul_assoc, (h.submatrix he).inv_mul_eye, M.eye_mul]

/-- Pivots of payable packets don't notice dropping other payable
packets (if the response after eliminating non-payables is tiled). -/
lemma PD.pivot_cut {D : M.Sq ι} (h : M.PD D) {m} (q : Fin m ↪ ι) (hr : M.PD r)
    (hti : (M.inv D).submatrix q q = M.tile _ (M.inv r)) (i) :
    let e := MatrixVolume.Process.cut q i
    MatrixVolume.pivot ((M.strip D).submatrix e e) (MatrixVolume.Process.head q i) =
      M.strip r := by
  intro e
  let f : Unit → _ := fun _ => MatrixVolume.Process.head q i
  have hh (x) (hx : x ∉ Set.range e) (j) : M.inv D x (e (f j)) = 0 := by
    have hn : ¬ ∀ k, x = q k → k ≤ i := fun h => hx ⟨⟨x,h⟩,rfl⟩
    push Not at hn
    obtain ⟨k,rfl,hk⟩ := hn
    change ((M.inv D).submatrix q q) k i = 0
    rw [hti, M.tile_apply, ite_eq_right hk.ne']
  have hi : (M.inv (D.submatrix e e)).submatrix f f = M.inv r := by
    change ((M.inv _).submatrix id f).submatrix f id = _
    rw [h.inv_submatrix_of_support e.injective f hh]
    change ((M.inv D).submatrix q q).submatrix (fun _ => i) (fun _ => i) = _
    rw [hti, M.tile_submatrix _ (Function.injective_of_subsingleton _), M.tile_unit]
  rw [← M.strip_submatrix, ← (h.submatrix e.injective).strip_pit]
  change M.strip (M.inv ((M.inv _).submatrix f f)) = _
  rw [hi, hr.inv_inv]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

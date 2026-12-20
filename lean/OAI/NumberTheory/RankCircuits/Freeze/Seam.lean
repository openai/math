module
public import OAI.NumberTheory.RankCircuits.Freeze.Weave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}


section
variable (J : Job E) (y : Fin E.r → Z)
    (h c : ℕ) (π : J.Gal) (d : Grid J.d → Grid J.d) (j : ℤ)

/-- Bivariate gate ratio. -/
def crossRatio (w : Z) (a b : Grid J.d) : J.K :=
  J.gate h w (a + j • d b) /
    (J.gate h w a * J.gate c (j • w) b * J.bow b (j • J.drift π (pr w)))

/-- Unary gate ratio. -/
def slopeRatio (w : Z) (b : Grid J.d) : J.K :=
  J.gate h w (d b) /
    (J.gate c w b * J.bow b (J.drift π (pr w)))

def thread (p : Pad J) : J.K :=
  ∏ i, J.gate h (y i) (p i)

def splice (x : Web J) : J.K :=
  ∏ i, crossRatio J h c π d j (y i) (x 0 i) (x 1 i)

def spliceLow (x : Pad J) : J.K :=
  ∏ i, slopeRatio J h c π d (y i) (x i)

theorem thread_ne (hy : ∀ i, pr (y i) ∈ J.main) (p : Pad J) :
    thread J y h p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => J.gate_ne _ (hy i) _)

theorem splice_eq (x : Web J) :
    splice J y h c π d j x =
      thread J y h (x 0 + j • (d ∘ x 1)) /
        (thread J y h (x 0) * thread J (j • y) c (x 1) *
         threadTone J (x 1) (j • adjust J y π)) := by
  rw [splice]
  simp only [crossRatio,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rfl

theorem spliceLow_eq (x : Pad J) :
    spliceLow J y h c π d x =
      thread J y h (d ∘ x) / (thread J y c x * threadTone J x (adjust J y π)) := by
  rw [spliceLow]
  simp only [slopeRatio,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rfl

end
namespace Reel

variable {L : Type*}

variable {J : Job E} (R : Reel J L) (y : Fin E.r → Z)
    (h c : ℕ) (π : J.Gal) (d : Grid J.d → Grid J.d) (j : ℤ)

def insertion (γ : J.Gal) : Matrix L L J.K :=
  -- product spelling without needing Fintype
  Matrix.of fun i k =>
    R.horizontal (thread J y h) ((R.place y γ)⁻¹ i) k

theorem hor_wave (z : Pad J) :
    R.horizontal (fun p => threadTone J p z) = pm J.K (R.hor z) :=
  render_wave (thread_perfect J) _ _ (fun _ => rfl)

theorem ver_wave (z : Pad J) :
    R.vertical (fun p => threadTone J p z) = pm J.K (R.ver z) :=
  render_wave (thread_perfect J) _ _ (fun _ => rfl)

variable [Fintype L]

theorem insertion_eq (γ : J.Gal) :
    R.insertion y h γ =
    pm J.K (R.place y γ) * R.horizontal (thread J y h) := by
  ext i k; obtain ⟨i,rfl⟩ := (R.place y γ).surjective i
  rw [pm_row,insertion,of_apply]
  simp

theorem decorated (σ : J.Gal) :
    mat R.action (tilt J c y σ j) * pm J.K (R.place y (σ*π)) =
    pm J.K (R.place y (σ*π)) * pm J.K (R.slope π j) *
      pm J.K (R.ver (j • adjust J y π)) * R.vertical (thread J (j • y) c) := by
  have markEq : mark J c (j • y) = thread J (j • y) c ∘ pad J := rfl
  have eq (q) : mat R.action (chip J q) = pm J.K (R.raw q) :=
    render_wave (A := R.action) (tone_perfect J) _ _ (fun _ => rfl)
  rw [mat_tilt,eq,markEq,mat_pad,mul_assoc,vertical_place, ← mul_assoc, ← pm_mul,
    raw_gauge_relative, ← mul_assoc (R.place ..), pm_mul,pm_mul]

variable (hy : ∀ i, pr (y i) ∈ J.main)
    (adj : ∀ x z, J.bow (d x) z = J.bow x (J.strain π z))
include hy adj

theorem intertwine (σ : J.Gal) :
    R.insertion y h (σ*π) * pm J.K (R.slope π j) =
      (mat R.action (tilt J c y σ j) * R.insertion y h (σ*π)) *
        R.woven (splice J y h c π d j) := by
  have aj : ∀ x z, J.bow (j • d x) z =
      J.bow x ((j • (J.strain π).toAddMonoidHom) z) := by
    intro x z; rw [Bichar.zsmul_left,adj, ← Bichar.zsmul_right]; rfl
  rw [insertion_eq, ← mul_assoc (mat _ _),decorated, ← ver_wave, ← woven_v,
      ← woven_v, ← woven_h, mul_assoc (pm _ _),slope,
      woven_pitch R _ _ (fun x => j • d x) aj]
  simp only [mul_assoc, ← woven_mul]
  congr 3
  funext x; simp only [Pi.mul_apply,splice_eq]
  have hy' : ∀ i, pr ((j • y) i) ∈ J.main := fun i => by
    rw [Pi.smul_apply,map_zsmul]; exact J.main.zsmul_mem (hy i) _
  have h1 := thread_ne J y h hy (x 0)
  have h2 := thread_ne J (j • y) c hy' (x 1)
  have h3 := (threadTone J).nz (x 1) (j • adjust J y π)
  change thread J y h (x 0 + j • (d ∘ x 1)) = _
  field_simp

theorem intertwine_high (σ : J.Gal) :
    R.insertion y h (σ*π) * pm J.K (R.spin (J.strain π⁻¹)) =
      R.insertion y c σ * R.horizontal (spliceLow J y h c π d) := by
  have perm : R.spin (J.strain π⁻¹) = R.place y π⁻¹ * R.hor (-adjust J y π) := by
    rw [place,inv_inv,mul_assoc, ← hor_add,add_neg_cancel,hor_zero,mul_one]
  rw [perm,pm_mul,insertion_eq,insertion_eq,
      mul_assoc, ← mul_assoc (R.horizontal _),
      R.horizontal_place _ _ _ d adj, mul_assoc (pm _ _),
      ← mul_assoc, ← pm_mul, ← place_mul,mul_inv_cancel_right,
      ← hor_wave, mul_assoc]
  simp only [← woven_h, ← woven_mul]
  congr 2
  funext x; simp only [Pi.mul_apply,spliceLow_eq,Bichar.neg_right]
  have h1 := thread_ne J y c hy (x 0)
  have h2 := (threadTone J).nz (x 0) (adjust J y π)
  field_simp

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys.Reel

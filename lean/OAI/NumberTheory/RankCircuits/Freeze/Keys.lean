module
public import OAI.NumberTheory.RankCircuits.Freeze.Candle
public import OAI.NumberTheory.RankCircuits.Spectral.Change

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}

variable (J : Job E)

abbrev Button (E : Env) := Fin E.r ⊕ Fin 2
abbrev Pad := Fin E.r → Grid J.d
abbrev Board := Button E → Grid J.d

abbrev Action (L : Type*) := Shift (Board J) L Unit

def pad (p : Board J) : Pad J := p ∘ Sum.inl

def shear (p : Board J) : Grid J.d →+ Grid J.d := J.doStrut.symm (p ∘ Sum.inr)

def join (a : Pad J) (f : Grid J.d →+ Grid J.d) : Board J :=
  Sum.elim a (J.doStrut f)

theorem pad_add (p q : Board J) : pad J (p+q) = pad J p + pad J q := rfl
theorem shear_add (p q : Board J) : shear J (p+q) = shear J p + shear J q :=
  J.doStrut.symm.map_add (p ∘ Sum.inr) (q ∘ Sum.inr)
@[simp] theorem pad_zero : pad J 0 = 0 := rfl
@[simp] theorem shear_zero : shear J 0 = 0 := J.doStrut.symm.map_zero

theorem pad_zsmul (p : Board J) (k : ℤ) : pad J (k • p) = k • pad J p := rfl
theorem shear_zsmul (p : Board J) (k : ℤ) : shear J (k • p) = k • shear J p :=
  map_zsmul J.doStrut.symm k (p ∘ Sum.inr)

@[simp] theorem pad_join (a f) : pad J (join J a f) = a := rfl
@[simp] theorem shear_join (a f) : shear J (join J a f) = f :=
  J.doStrut.symm_apply_apply f

def tone : Bichar (Board J) J.K := J.bow.pi _

theorem tone_perfect : (tone J).Perfect := J.bow_perfect.pi _

theorem tone_join (p : Board J) (a f) :
    tone J p (join J a f) = (∏ i, J.bow (pad J p i) (a i)) *
      ∏ i, J.bow (p (.inr i)) (f (J.strut i)) := by
  rw [tone,Bichar.pi_apply,Fintype.prod_sum_type]; rfl

theorem board_card : Fintype.card (Board J) = (J.d ^ 2) ^ (E.r+2) := by
  simp [Board, Grid.card, Button]

/-- Gauge key: combines inverse strain (on shear registers)
with the drift inherent in transported labels. -/
def gauge (y : Fin E.r → Z) (σ : J.Gal) : Board J :=
  join J (fun i => J.drift σ⁻¹ (pr (y i))) (J.strain σ⁻¹).toAddMonoidHom

def chip (q : Board J) (p : Board J) : J.K := tone J p q

theorem chip_add (q s : Board J) : chip J (q+s) = chip J q * chip J s :=
  funext fun p => (tone J).right p q s

theorem chip_ne (q p : Board J) : chip J q p ≠ 0 := (tone J).nz p q

def mark (c : ℕ) (y : Fin E.r → Z) (p : Board J) : J.K :=
  ∏ i, J.gate c (y i) (pad J p i)

theorem mark_ne (c : ℕ) {y : Fin E.r → Z} (h : ∀ i, pr (y i) ∈ J.main)
    (p : Board J) : mark J c y p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => J.gate_ne _ (h i) _)

@[simp] theorem mark_zero (c : ℕ) : mark J c 0 = 1 := by
  funext; simp [mark]

/-- Angle gate on each σ-branch. -/
def tilt (c : ℕ) (y : Fin E.r → Z) (σ : J.Gal) (j : ℤ) : Board J → J.K :=
  chip J (j • gauge J y σ) * mark J c (j • y)

theorem tilt_ne (c : ℕ) {y : Fin E.r → Z} (h : ∀ i, pr (y i) ∈ J.main)
    (σ : J.Gal) (j : ℤ) (p : Board J) :
    tilt J c y σ j p ≠ 0 :=
  mul_ne_zero (chip_ne _ _ _) (mark_ne _ _ (by
    intro i; rw [Pi.smul_apply,map_zsmul]; exact J.main.zsmul_mem (h i) _) _)

@[simp] theorem chip_zero : chip J 0 = 1 := by funext; simp [chip]

@[simp] theorem tilt_zero (c : ℕ) (y : Fin E.r → Z) (σ : J.Gal) :
    tilt J c y σ 0 = 1 := by simp [tilt]

def sense (v : Fin E.r → ℤ) (p : Board J) : Grid J.d :=
  ∑ i, v i • pad J p i

def listen (c : ℕ) (v : Fin E.r → ℤ) (t : Grid J.d → J.K) (p : Board J) : J.K :=
  t (c • sense J v p)

variable {J} {L : Type*} (A : Action J L)

open Classical in
/-- Matrix of a spectral array. No data instances needed. -/
def mat (u : Board J → J.K) : Matrix L L J.K :=
  Shift.mat A (tone J) (fun p => u p.2)

section
variable [DecidableEq L]

theorem mat_eq (u : Board J → J.K) :
    mat A u = Shift.mat A (tone J) (fun p => u p.2) := by
  rename_i d
  have e : d = Classical.typeDecidableEq _ := Subsingleton.elim ..
  subst d; rfl

theorem mat_chip (q : Board J) (i j : L) :
    mat A (chip J q) i j = if i = A.go q j then 1 else 0 := by
  rw [mat_eq]; exact A.wave (tone_perfect J) q i j

@[simp] theorem mat_one : mat A 1 = 1 := by
  ext i j; rw [← chip_zero,mat_chip,A.zero,one_apply]

variable [Fintype L]

def spec : Spectrum J.K L (Board J) :=
  (A.spec (tone_perfect J)).map Prod.snd

theorem spec_mat (u : Board J → J.K) :
    (spec A).mat u = mat A u := (mat_eq ..).symm

theorem spec_den : (spec A).den = (J.d ^ 2) ^ (E.r + 2) :=
  board_card J
end

theorem mat_mul [Fintype L] (u v : Board J → J.K) :
    mat A (u*v) = mat A u * mat A v := by
  classical
  rw [← spec_mat,map_mul,spec_mat,spec_mat]

theorem mat_inv_right [Fintype L] [DecidableEq L] (u : Board J → J.K)
    (h : ∀ p, u p ≠ 0) : mat A u * mat A u⁻¹ = 1 := by
  rw [← mat_mul, ← mat_one A]
  congr 1; funext p; exact mul_inv_cancel₀ (h p)

theorem mat_comm [Fintype L] (u v : Board J → J.K) :
    mat A u * mat A v = mat A v * mat A u := by
  rw [← mat_mul, mul_comm u, mat_mul]

theorem mat_tilt [Fintype L] (c : ℕ) (y : Fin E.r → Z) (σ : J.Gal) (j : ℤ) :
    mat A (tilt J c y σ j) =
      mat A (chip J (j • gauge J y σ)) * mat A (mark J c (j • y)) :=
  mat_mul ..

/-- Chip matrix is exactly a permutation. -/
theorem mulVec_chip [Fintype L] (q : Board J) (x : L → J.K) (i : L) :
    (mat A (chip J q) *ᵥ x) (A.go q i) = x i := by
  classical
  simp [mulVec,dotProduct,mat_chip,A.eq]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

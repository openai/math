module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Sections

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι : Type*} [Fintype ι]

/-- Relaxed section: line tests after dilation by `n`. -/
def Loose (T : Theta) (n : ℕ) (D : Matrix ι ι ℤ) (z : ι → Z)
    (f : (ι → Z) → ℂ) : Prop :=
  ∀ a x, T.Sec ((n:ℤ)^2 * ((D *ᵥ a) ⬝ᵥ a))
    ((n:ℤ) • (pair a z + pair (D *ᵥ a) x))
    (fun t => cut D f a x ((n:ℤ) • t))

variable {T : Theta} {n : ℕ} {D E : Matrix ι ι ℤ} {z : ι → Z}
    {f g : (ι → Z) → ℂ}

theorem Loose.smul (hf : Loose T n D z f) (c : ℂ) : Loose T n D z (c • f) :=
  fun a x => ((hf a x).const_mul c).congr (fun _ => by simp [cut, mul_assoc])

theorem Loose.sum {I : Type*} {s : Finset I} {f : I → (ι → Z) → ℂ}
    (h : ∀ i ∈ s, Loose T n D z (f i)) :
    Loose T n D z (∑ i ∈ s, f i) :=
  fun a x => (Theta.Sec.sum (fun i hi => h i hi a x)).congr
    (fun _ => by simp [cut, Finset.sum_apply, Finset.sum_mul])

/-- Phase-corrected shift in a period direction. -/
def deck (D : Matrix ι ι ℤ) (a : ι → ℤ) (l : Z) :
    Module.End ℂ ((ι → Z) → ℂ) where
  toFun f x := cut D f a x l / eps l ^ ((D *ᵥ a) ⬝ᵥ a)
  map_add' _ _ := by funext x; simp [cut, add_mul, add_div]
  map_smul' _ _ := by funext x; simp [cut, mul_assoc, mul_div_assoc]

theorem deck_apply (a l x) :
    deck D a l f x = cut D f a x l / eps l ^ ((D *ᵥ a) ⬝ᵥ a) := rfl

theorem deck_zero (a) : deck D a 0 f = f := by
  funext x; simp [deck_apply, cut]

theorem deck_mul (a l) :
    deck (D+E) a l (f*g) = deck D a l f * deck E a l g := by
  funext
  simp only [Pi.mul_apply, deck_apply, cut, add_mulVec, add_dotProduct,
    pair_add_left, phase.add_left, zpow_add₀ (eps_ne _)]
  ring_nf

variable {l m : Z}

theorem deck_add (hl : pr l = 0) (hm : pr m = 0) (a) :
    deck D a (l+m) f = deck D a l (deck D a m f) := by
  funext x
  simp only [deck_apply, cut, tens_add_right, pair_add_right, pair_tens,
    expand_bichar, add_assoc]
  have h : eps (l+m) = eps m * eps l * (phase l m)⁻¹ := by
    rw [add_comm, eps_add hm hl, phase_swap]
  rw [h]
  change _ = _
  mon_eq

theorem deck_comm (sym : D.IsSymm) (hl : pr l = 0) (hm : pr m = 0) (a b) :
    deck D a l (deck D b m f) = deck D b m (deck D a l f) := by
  have h : phase l m = phase m l := by
    rw [phase_swap]
    exact inv_eq_of_mul_eq_one_left (by rw [← sq, phase_sq_period hm hl])
  funext x
  simp only [deck_apply, cut, pair_add_right, pair_tens, expand_bichar]
  rw [swap b a D sym, h, add_right_comm]
  ring

theorem Sec.fixed (hf : Sec T D z f) (a) (hl : pr l = 0) :
    deck D a l f = f := by
  funext x
  have h := (hf a x).per hl 0
  simp only [add_zero, mult_zero_right] at h
  rw [deck_apply, h, mul_div_cancel_left₀ _ (zpow_ne_zero _ (eps_ne _))]
  simp [cut]

theorem Loose.fixed (hf : Loose T n D z f) (a) (hl : pr l = 0) :
    deck D a (n • l) f = f := by
  funext x
  have h := (hf a x).per hl 0
  simp only [add_zero, mult_zero_right, smul_zero] at h
  rw [deck_apply, ← natCast_zsmul l n, h, eps_zsmul, ← _root_.zpow_mul,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ (eps_ne _))]
  simp [cut]

theorem Loose.strict (hf : Loose T n D z f) (hn : n ≠ 0)
    (fixed : ∀ a l, pr l = 0 → deck D a l f = f) : Sec T D z f := by
  intro a x
  refine Theta.sec_of_pull hn ?_ (by simpa only [natCast_zsmul] using hf a x)
  intro l hl t
  calc
    cut D f a x (l+t) = mult l t ^ ((D *ᵥ a) ⬝ᵥ a) * cut D (deck D a l f) a x t := by
      rw [add_comm]
      simp only [cut, mult, deck_apply, tens_add_right, pair_add_right, pair_tens,
        expand_bichar, add_assoc]
      rw [phase_swap t l]
      mon_eq
    _ = _ := by rw [fixed a l hl]

theorem Loose.shift (hf : Loose T n D z f) (sym : D.IsSymm) (a) (hl : pr l = 0) :
    Loose T n D z (deck D a l f) := by
  intro b x
  have h := hf b (x + tens a l)
  rw [pair_add_right, pair_tens, swap b a D sym, ← add_assoc, smul_add] at h
  refine ((h.relabel (by simp [hl])).const_mul
    (phase (pair (D *ᵥ a) x) l / eps l ^ ((D *ᵥ a) ⬝ᵥ a))).congr fun t => ?_
  rw [show ∀ u v : Z, u - (u + v) = -v from fun _ _ => by abel]
  simp only [cut, deck_apply, pair_add_right, pair_tens, expand_bichar]
  rw [swap b a D sym, phase_swap t l, add_right_comm]
  mon_eq

end OAI.NumberTheory.RankCircuits.Spectral.Exterior

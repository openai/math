module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
import all OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Witt.Bounds

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]

variable [DecidableEq α]

variable (p) in
/-- Share substitution, using the ith coordinate as the shared factor
and leaving multipliers in all the other coordinates. -/
@[expose] public def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)

/-- Weight recording the exponent of the ith base slot. -/
@[expose] public def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0

variable {w : σ → ℝ} {i : α} {r : α → ℕ}
  {f : WP α s R} {d : ℝ}

/-- First, with the ith multiplier fixed at 1 and no perturbations. -/
lemma low_of_share (hf : Low (baseWt i) d (share p i r f)) (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R))
    (hi : x i = G ^ r i) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  let z := fun j => if j = i then G else Y j
  rw [show waeval x f = waeval z (share p i r f) by
    rw [share, algHom_waeval]
    refine waeval_congr (fun j => ?_) f
    rw [map_mul, map_pow, map_waeval_wx]
    by_cases hj : j = i
    · subst j; simpa [z] using hi
    · simpa [hj, z] using hY j]
  refine hf.waeval fun j a => ?_
  unfold baseWt
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa only [z, ↓reduceIte, W.base_apply] using hG
  · exact Low.any hw

/-! ## Formal variables for the substitutions -/

inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)

open Var

def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j

/-- Weight in formal variables, charging one per G-base and k times weight
in the perturbations. -/
def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val

variable {k : ℕ}

omit [Fact p.Prime] [DecidableEq α] in
lemma charge_nonneg (v : Var α × Fin s) : 0 ≤ charge p k v := by
  unfold charge; split
  · split <;> positivity
  · exact le_rfl
  · positivity

omit [DecidableEq α] in
lemma low_g :
    Low (charge p k) 1 (W.base (wx (p := p) (s := s) (R := R) (g (α := α)))) := by
  rw [base_wx]; exact Low.X (by simp [charge])

omit [DecidableEq α] in
lemma low_specialize {q : WP (Var α) s R} (hq : Low (charge p k) d q)
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (pack G Y Δ) q) := by
  refine hq.waeval ?_
  rintro (_ | j | j) a
  · change Low w (if a = 0 then 1 else 0) (G.slot a)
    split
    · subst a; exact hG
    · exact Low.any hw
  · exact Low.any hw
  · exact hΔ _ _

/-! ## Freeing the multiplier -/

open OAI.NumberTheory.ABC.Vanishing

/-- Shear by powers of Yᵢ₀. In the Witt ring the resulting jth multiplier
has form `[Yᵢ₀]^(r j) Uⱼ`, with Uᵢ having base 1. -/
def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0

variable [CharP R p]

/-- Lift a root of Uᵢ through nilpotents. After the shear we can thus
truly absorb the ith multiplier into G, retaining all other divisibilities. -/
lemma slide_root (hi : ¬ p ∣ r i) :
    let Y' : α → W p s (WP (Var α) s R) :=
      fun j => W.map (Shear.send (y i, 0) (slide p i r)) (wx (y j))
    ∃ v, Y' i = v ^ r i ∧ ∀ j, v ^ r j ∣ Y' j := by
  intro Y'
  let U : W p s (WP (Var α) s R) :=
    W.mk fun a => if a = 0 then 1 else X (y i, a)
  have hU : W.base U = 1 := by simp [W.base_apply, U]
  obtain ⟨u, hu⟩ := Stability.root hi U hU
  have hri : 0 < r i := Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero p))
  have hu' : IsUnit u := by
    have : IsUnit (u ^ r i) := by rw [hu, W.isUnit_iff, hU]; exact isUnit_one
    exact isUnit_of_dvd_unit (dvd_pow_self u hri.ne') this
  let x : W p s (WP (Var α) s R) := W.teich (X (y i, 0))
  have he : Y' i = (x * u) ^ r i := by
    rw [mul_pow, hu]
    refine W.ext fun a => ?_
    rw [show x ^ r i = W.teich ((X (y i, 0)) ^ r i) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    by_cases ha : a = 0
    · subst a; simp [Y', slide, U, ← pow_succ, Nat.sub_add_cancel hri]
    · simp [Y', slide, U, ha, pow_mul]
  refine ⟨_, he, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact he.symm.dvd
  rw [mul_pow]
  have ey : Y' j = x ^ r j * wx (y j) := by
    refine W.ext fun a => ?_
    rw [show x ^ r j = W.teich ((X (y i, 0)) ^ r j) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    simp [Y', slide, hj, pow_mul]
  rw [ey]
  exact mul_dvd_mul_left _ ((hu'.pow _).dvd)

lemma low_free_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f)) :
    Low (charge p 0) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j)) f) := by
  -- Yᵢ₀ has charge 0: shear preserves charge.
  apply Stability.low_of_shear (r := slide p i r) (b := (y i, 0)) (v := charge p 0)
  · intro z; rw [show charge p 0 (y i, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv, hd⟩ := slide_root (s := s) (R := R) hi
  rw [algHom_waeval]
  simp only [map_mul, map_pow,
    Stability.map_wx_same (r := slide p i r) _ g (fun _ => rfl)]
  refine low_of_share hf charge_nonneg (wx g * v) ?_ _ ?_ ?_
  · rw [map_mul]
    exact low_g.mul_right charge_nonneg
  · rw [mul_pow, ← hv]
  · intro j
    rw [mul_pow]
    exact mul_dvd_mul_left _ (hd j)

lemma low_free (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R)) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  have h := low_specialize (low_free_formal hi hf) hw G Y 0 hG (fun _ => WLow.zero)
  rw [funext hY]
  simpa only [algHom_waeval, map_mul, map_pow, map_waeval_wx, pack] using h

/-! ## Perturbation -/

/-- Shear on the perturbation variables, adding their cost to G₀-degree. -/
def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0

lemma low_translated_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) :
    Low (charge p k) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j) + wx (δ j)) f) := by
  -- G₀ has charge 1: after shear, charge with k=0 matches original charge with k.
  apply Stability.low_of_shear (r := shrink p k) (b := (g, 0)) (v := charge p 0)
  · rintro ⟨(_ | j | j), a⟩ <;> simp [shrink, charge]
  rw [algHom_waeval]
  refine low_free hi hf charge_nonneg _ low_g _ fun j => ?_
  rw [map_add, map_mul, map_pow, Stability.map_wx_same _ g (fun _ => rfl)]
  refine dvd_add (dvd_mul_right _ _) ?_
  let G := wx (p := p) (s := s) (R := R) (g (α := α))
  calc
    _ ∣ W.teich (W.base G) ^ k := Stability.dvd_teich_power _ (hk j)
    _ ∣ _ := by
      refine ⟨wx (δ j), W.ext fun a => ?_⟩
      rw [← map_pow, W.slot_teich_mul]
      simp [shrink, G, pow_mul]

/-- Stability of share divisibility at order d, for perturbation charged
k times slot weight (an arbitrary-specialization formulation). -/
public theorem stability (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ R)} {Y Δ : α → W p s (MvPolynomial σ R)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (fun j => G ^ r j * Y j + Δ j) f) := by
  have h := low_specialize (low_translated_formal hi hf hk) hw G Y Δ hG hΔ
  simpa only [algHom_waeval, map_add, map_mul, map_pow, map_waeval_wx, pack] using h

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

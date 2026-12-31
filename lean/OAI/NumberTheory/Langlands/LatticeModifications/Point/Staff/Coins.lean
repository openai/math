module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Pence
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Larder
import OAI.Analysis.Langlands.Growth.Tactic

/-! Polynomial scale allowances. Bank count n = ⌊x^m⌋, choose main exponent m+6. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Analysis.Langlands

open Filter Topology Rates

structure Coins (b : Buffet) (x : ℝ) (n : ℕ) (A K tap c L : ℝ) : Prop extends Pence b where
  large_x : 1 ≤ x
  tax : A*b.Z ≤ b.D
  banks : 0 < n
  few : (n:ℝ) ≤ b.D
  mass : x^5 ≤ (b.B/b.Z)/(K*n)
  recut : Real.exp c ≤ x
  tip : L * x ^ (-0.05:ℝ) ≤ 1
  ceil : b.B * b.cap ≤ cap x
  aperture : (cap x)⁻¹ ≤ tap

def power (b : Buffet) (β : ℕ) : ℝ := (↑(β * (2*b.n+4)) : ℝ)

variable {b : Buffet}

lemma power_large (b : Buffet) {β : ℕ} (pos : 0 < β) : 1 ≤ power b β := by
  unfold power
  exact_mod_cast (show 1 ≤ β*(2*b.n+4) from Nat.mul_pos pos (by omega))

lemma power_eq (b : Buffet) (x : ℝ) (β) : x ^ power b β = (b.year β x).D := by
  rw [power, Real.rpow_natCast, pow_mul]
  rfl

lemma δ_tendsto (b : Buffet) {β : ℕ} (pos : 0 < β) :
    Tendsto (fun x => (b.year β x).δ) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  change Tendsto (fun x : ℝ => (x^β)⁻¹ ^ (b.n+1)) atTop _ ∧ _

  refine ⟨?_,(eventually_gt_atTop 0).mono fun x hx =>
    pow_pos (inv_pos.mpr (pow_pos hx _)) _⟩
  simpa using ((tendsto_pow_atTop (α := ℝ) pos.ne').inv_tendsto_atTop).pow (b.n+1)

private lemma bounds (g : b.Clean) (β : ℕ) (L tap : ℝ) (ht : 0 < tap) :
    ∀ᶠ x : ℝ in atTop, L * x ^ (-0.05:ℝ) ≤ 1 ∧
      (b.year β x).B * (b.year β x).cap ≤ cap x ∧ (cap x)⁻¹ ≤ tap := by
  apply Growth.atTopReal
  intro U _ hx
  simp only [eventually_and, Buffet.cap, Buffet.year, Buffet.D, Buffet.scale,
    ← pow_mul, cap, pot]
  refine ⟨?_, ?_, ?_⟩
  · growth [hx]
  · growth [hx,g.tension,g.count,g.width]
  · growth [hx, ht]

lemma coins (g : b.Clean) (m : ℕ) (A K tap c L : ℝ) (hk : 0 < K) (ht : 0 < tap) :
    ∀ᶠ x : ℝ in atTop, Coins (b.year (m+6) x) x ⌊x^m⌋₊ A K tap c L := by
  have Y : Tendsto (fun x : ℝ => x^(m+6)) atTop atTop := tendsto_pow_atTop (by omega)
  filter_upwards [Y.eventually (Pence.eventually_scale g),
    eventually_ge_atTop 1, Y.eventually (eventually_ge_atTop (A*b.Z)),
    eventually_ge_atTop (K*b.Z), eventually_ge_atTop (Real.exp c), bounds g (m+6) L tap ht]
    with x p hx tax gain recut bnd
  have xp := zero_lt_one.trans_le hx
  have large : x^(m+6) ≤ (b.year (m+6) x).D :=
    (le_mul_of_one_le_left p.B.le g.width).trans p.wage
  have many : 0 < ⌊x^m⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ hx)
  have few := Nat.floor_le (pow_nonneg xp.le m)
  refine ⟨p,hx,tax.trans large,many,
    few.trans ((pow_le_pow_right₀ hx (by omega)).trans large),
    ?_,recut,bnd.1,bnd.2.1,bnd.2.2⟩
  change x ^ 5 ≤ x^(m+6)/b.Z / _
  rw [le_div_iff₀ (by positivity), le_div_iff₀ g.tension]
  calc
    _ = x ^ 5 * (K*b.Z) * ⌊x^m⌋₊ := by ring
    _ ≤ x ^ 5 * x * x^m := by gcongr
    _ = _ := by ring

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

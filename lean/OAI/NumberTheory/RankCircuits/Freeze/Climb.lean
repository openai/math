module

public import OAI.NumberTheory.RankCircuits.Freeze.Rung
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

private theorem ladder_aux (f : ℕˢ → g.R) (t : ℕˢ → ℝˢ) (lt : Legal t)
    (lf : Legal f) (n : ℕˢ) (hn : g.Mod n)
    (m : ∀ i ≤ n, g.Mod (t i))
    (step : ∀ i < n, f (i+1) ≤ f i + g.res (t (i+1) - t i)) :
    f n - g.res (t n) ≤ f 0 - g.res (t 0) := by
  let u (i : ℕˢ) := g.res (t (min i n))
  have lu : Legal u :=
    Scale.legal_res_of_mod (by legal) fun i => m _ (min_le_right ..)
  have e (i) (h : i ≤ n) : u i = g.res (t i) := by unfold u; rw [min_eq_left h]
  rw [← e n le_rfl, ← e 0 (by standardize; simp)]
  exact Legal.descend (f := fun i => f i - u i) (by legal) hn fun i h => by
    have hi : i + 1 ≤ n := by standardize with h; exact h
    rw [e i h.le,e _ hi]
    have r := step i h
    rw [Scale.res_sub (m _ hi) (m _ h.le)] at r
    linarith

@[internal] private def rung (E : Env) (a i : ℕˢ) := a * std E.ℓ ^ i

variable {a b : ℕˢ}

private theorem climb_to (ab : a ∣ b) (hb : b ∣ masterN E) :
    ∃ n : ℕˢ, n ≤ depthN E ∧ rung E a n = b := by
  standardize with ab hb
  obtain ⟨m,rfl⟩ := ab
  have hm := dvd_trans (dvd_mul_left m a) hb
  obtain ⟨n,s,rfl⟩ := (Nat.dvd_prime_pow E.ell.prop).mp hm
  exact ⟨n,s,rfl⟩

theorem rung_le {r : ℕˢ} (h : r ∣ b) (hb : b ∣ masterN E) : (r:ℝˢ) ≤ b := by
  standardize with h hb
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hb (pow_pos E.ell.prop.pos _)) h)

@[internal,trop_unfold] def levelCharge (ρ : ℝˢ) (c : ℕˢ) :=
  ρ * (c:ℝˢ)^2

private theorem doubles {ρ : ℝˢ} (p : 0 ≤ ρ) (c : ℕˢ) :
    2 * levelCharge ρ c ≤ levelCharge ρ (c * std E.ℓ) := by
  standardize with p
  have e : (2:ℝ) ≤ E.ℓ := by exact_mod_cast E.ell.prop.two_le
  norm_num; rw [mul_pow,← mul_assoc ρ,mul_comm (2:ℝ)]
  gcongr; nlinarith

namespace Reef

variable (R : Reef E V) (X : V.Pt)

theorem climb {ρ δ : ℝˢ} (depth : g.Mod (depthN E))
    (ab : a ∣ b) (hb : b ∣ masterN E)
    (pr : 0 ≤ ρ) (pd : 0 ≤ δ) (mr : g.Mod (levelCharge ρ b)) (md : g.Mod δ)
    (pay : ∀ r, a ∣ r → r ∣ b → R.Paid X r (g.res (δ + levelCharge ρ r)))
    (y : Strings E) (hy : ∀ r, a ∣ r → r ∣ b → Batten r y) :
    R.spray X (mark a y) (mark b y) ≤
      g.res (ballast E * (depthN E * δ + levelCharge ρ b)) := by
  obtain ⟨n,t,e⟩ := climb_to ab hb
  let r (i) := rung E a i
  have r0 : r 0 = a := by unfold r rung; standardize; simp
  have rs (i) : r (i+1) = r i * std E.ℓ := by
    unfold r; standardize; rw [pow_succ,mul_assoc]
  have ar (i) : a ∣ r i := by unfold r; standardize; exact dvd_mul_right ..
  have rb {i} (h : i ≤ n) : r i ∣ b := by
    rw [← e]; unfold r; standardize with h; exact mul_dvd_mul_left _ (pow_dvd_pow _ h)
  let F i := R.spray X (mark a y) (mark (r i) y)
  let B : ℝˢ := ballast E
  let tkn (i : ℕˢ) := B * (i * δ + levelCharge ρ (r i))
  have td (i) (h : i ≤ n) : 0 ≤ (i:ℝˢ) ∧ (i:ℝˢ) ≤ depthN E := by
    standardize with h t; exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (h.trans t)⟩
  have bp : 0 ≤ (ballast E : ℝˢ) := Nat.cast_nonneg _
  have bm : g.Mod (ballast E : ℝˢ) := by
    rw [show (ballast E : ℝˢ) = std (ballast E : ℝ) by standardize; rfl]
    trop
  have nn (i) : 0 ≤ (r i : ℝˢ) := by unfold r; standardize; positivity
  have tm (i) (h : i ≤ n) : g.Mod (tkn i) := by
    unfold tkn B; trop [nn i, td i h, rung_le (rb h) hb]
  have step (i) (h : i < n) : F (i+1) ≤ F i + g.res (tkn (i+1) - tkn i) := by
    have h' : i+1 ≤ n := by standardize with h; exact h
    apply (R.triangle X _ (mark (r i) y) _).trans
    have bp := pay _ (ar i) (rb h.le)
    have h₁ := hy _ (ar i) (rb h.le)
    have h₂ := hy _ (ar _) (rb h')
    have h₃ : r (i+1) ∣ masterN E := by
      have v := rb h'
      standardize with hb v; exact dvd_trans v hb
    refine add_le_add le_rfl ?_
    rw [rs] at h₂ h₃ ⊢
    apply (bp.step h₃ h₁ h₂).trans
    have diff : B * (δ + levelCharge ρ (r i)) ≤ tkn (i+1) - tkn i := by
      unfold tkn
      rw [← mul_sub,rs,show ((i+1:ℕˢ):ℝˢ) = (i:ℝˢ) + 1 by standardize; simp]
      apply mul_le_mul_of_nonneg_left _ (by unfold B; trop)
      linarith only [doubles (E := E) pr (r i)]
    unfold B at diff
    have mm : g.Mod (δ + levelCharge ρ (r i)) := by trop [nn i, rung_le (rb h.le) hb]
    rw [← g.res_natCast, ← g.res_mul bm mm]
    rtrop [nn i, tm _ h', tm _ h.le, rung_le (rb h.le) hb]
  have h := ladder_aux F tkn (by unfold tkn r; legal) (by unfold F r; legal) n
    (by trop [td n le_rfl]) tm step
  have f0 : F 0 = 0 := by unfold F; rw [r0,R.spray_self]
  have fn : F n = R.spray X (mark a y) (mark b y) := by unfold F r; rw [e]
  have z : 0 ≤ n := by standardize; simp
  have t0 : 0 ≤ tkn 0 := by unfold tkn B; trop [td _ z]
  have tn : tkn n ≤ ballast E * (depthN E * δ + levelCharge ρ b) := by
    unfold tkn B r; rw [e]; gcongr; exact (td n le_rfl).2
  rw [← fn]
  rtrop [tm n le_rfl,tm 0 z]

end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze

module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Lantern
public import OAI.NumberTheory.RankCircuits.XL.Pit.Gauge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Loop
variable (L : Loop p) {c : L.H → F p} {r : QL p}

def Start (c : L.H → F p) := ∃ r, Glow c r

def Depth (n : ℕ) (c : L.H → F p) := ∃ r, Glow c r ∧ ‖r-1‖ ≤ ‖L.q‖ ^ n

lemma cut_pos : 0 < L.cut := Nat.mul_pos L.d_pos p.2.pos

lemma shallow {n : ℕ} (hn : 0 < n) (h : ‖r-1‖ ≤ ‖L.q‖ ^ n) : ‖r-1‖ < 1 :=
  h.trans_lt (pow_lt_one₀ L.q_pos.le L.q_lt hn.ne')

open IsUltrametricDist

lemma match_norm {x y : QL p} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ :=
  calc
    _ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
    _ = _ := (norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

lemma near_unit (h : ‖r-1‖ < 1) : ‖r‖ = 1 :=
  (match_norm (by rwa [norm_one])).trans norm_one

lemma terminal (hc : L.Depth L.cut c) : c = 0 := by
  obtain ⟨r,hr,h⟩ := hc
  funext g
  by_contra ne
  have ne' : c g ≠ 0 := ne
  let t := μ (c g) - 1
  have he : ‖t‖ = ‖L.q‖ ^ L.cut := L.cut_μ ne'
  have tp : 0 < ‖t‖ := he.symm ▸ pow_pos L.q_pos _
  have fixed : g.val t = t := by
    dsimp [t]
    rw [map_sub, map_one, μ_act, L.ω_eq g.property, one_mul]
  have hh := (mem_inertia_iff p).mp g.property.1 ((r-1)/t)
    (by rw [norm_div, div_le_one tp, he]; exact h)
  rw [map_div₀, fixed, map_sub, map_one, hr.2, ← sub_div,
    sub_sub_sub_cancel_right, ← sub_one_mul, mul_div_cancel_left₀ _ (norm_pos_iff.mp tp)] at hh
  exact hh.ne (near_unit (L.shallow L.cut_pos h))

lemma depth_zero (n : ℕ) : L.Depth n 0 :=
  ⟨1, ⟨one_ne_zero, fun g => by rw [map_one, Pi.zero_apply, μ_zero, mul_one]⟩,
    by rw [sub_self,norm_zero]; exact pow_nonneg (norm_nonneg _) _⟩

lemma deeper {n : ℕ} (hr : Glow c r) (h : ‖r-1‖ < ‖L.q‖ ^ n) : L.Depth (n+1) c := by
  rcases le_or_gt ‖r-1‖ (‖L.q‖ ^ L.cut) with hs|hs
  · rw [L.terminal ⟨r,hr,hs⟩]
    exact L.depth_zero _
  have hu := near_unit (h.trans_le (pow_le_one₀ L.q_pos.le L.q_lt.le))
  let x := ∏ a : F p, (μ a * r - 1)
  have eq (a : F p) : ‖μ a * r - 1‖ = ‖r-1‖ := by
    by_cases e : a = 0
    · rw [e,μ_zero,one_mul]
    apply match_norm
    rw [sub_sub_sub_cancel_right, ← sub_one_mul, norm_mul, hu, mul_one, L.cut_μ e]
    exact hs
  have he : ‖x‖ = ‖r-1‖ ^ (p : ℕ) := by simp [x,norm_prod,eq,F,ZMod.card]
  have xp : x ≠ 0 := norm_pos_iff.mp (by rw [he]; exact pow_pos ((pow_pos L.q_pos _).trans hs) _)
  have hf (g : L.H) : g.val x = x := by
    unfold x
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.addRight (c g)) _ _ (fun a => ?_)

    rw [map_sub,map_one,map_mul,μ_act,L.ω_eq g.property,one_mul,hr.2,
      ← mul_assoc, ← μ_add]
    rfl
  obtain ⟨m,hm⟩ := L.fixed_extract xp hf (norm_nonneg _) he
  refine ⟨r,hr,?_⟩
  rw [hm, ← zpow_natCast] at h ⊢
  have : (n : ℤ) < m := lt_of_not_ge (fun he => h.not_ge (L.anti.antitone he))
  exact L.anti.antitone (by omega)

lemma deeper_of_close {n : ℕ} (hr : Glow c r) {y : QL p}
    (hf : ∀ g : L.H, g.val y = y) (h : ‖r-y‖ < ‖L.q‖ ^ n * ‖r‖) : L.Depth (n+1) c := by
  have hy : ‖y‖ = ‖r‖ := match_norm (by
    rw [norm_sub_rev]
    exact h.trans_le (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ L.q_pos.le L.q_lt.le)))
  have yp : 0 < ‖y‖ := hy.symm ▸ norm_pos_iff.mpr hr.1
  have yn := norm_pos_iff.mp yp
  apply L.deeper (hr.scale (inv_ne_zero yn) (fun g => by rw [map_inv₀,hf]))
  rw [← div_eq_inv_mul, div_sub_one yn, norm_div, div_lt_iff₀ yp, hy]
  exact h

lemma deeper_divisible {n : ℕ} (hn : 0 < n) (hd : (p : ℕ) ∣ n)
    (hc : L.Depth n c) : L.Depth (n+1) c := by
  obtain ⟨r,hr,h⟩ := hc
  rcases h.lt_or_eq with lt|eq
  · exact L.deeper hr lt

  obtain ⟨z,-,hz,hf⟩ := L.match_fixed (n := n) (x := r-1)
    (by exact_mod_cast hd) (by rw [zpow_natCast, eq])
  refine L.deeper_of_close hr (y := 1+z) (fun g => by rw [map_add,map_one,hf]) ?_
  rw [← sub_sub, near_unit (L.shallow hn h), mul_one, ← eq]
  exact hz

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit

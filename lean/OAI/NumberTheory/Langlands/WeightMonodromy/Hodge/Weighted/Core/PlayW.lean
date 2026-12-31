module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.BundleW
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.Often

/-!
# Playing with W bands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real _root_.Filter

namespace Core

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {c : Core p} {C k n : ℕ} {s : Stage} {D ε δ : ℝ}

private lemma near (b : ℕ) (v : FinPlace ℚ) (z : QpBar p)
    (hγ : ‖c.emb c.γ‖ ≤ (p:ℝ)^b)
    (hz : ‖c.obs v - z‖ ≤ ((p:ℝ)^(b*100))⁻¹) :
    c.Near b (z * c.emb c.γ) (c.trace v.p) := by
  rw [Near, trace_eq, ← sub_mul,norm_mul,norm_sub_rev z]
  have pb := one_le_pow₀ (p_one p).le (n := b)
  have pb0 := zero_lt_one.trans_le pb
  apply (mul_le_mul hz hγ (norm_nonneg _) (inv_nonneg.mpr (by positivity))).trans
  rw [pow_mul]
  rw [← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ (by positivity) pb0,
    ← sq, one_mul]
  exact pow_le_pow_right₀ pb (by decide)

private theorem receipt_eq (h : s.kx = s.ky)
    (x : Slip c.K s.b s.kx)
    (one : x.cost x 1 ≤ ε * s.b)
    (many : Trim (start p s.m) D δ fun q => x.cost x (c.trace q) ≤ ε * s.b) :
    Nonempty (c.Receipt s ε D δ) := by
  cases s
  cases h
  exact ⟨⟨_,le_rfl,Nat.le_self_pow (by decide) _,fun _ => rfl,x,x,one,one,many,many⟩⟩

variable [WeilHeightFacts]

private theorem receiptW {η : ℝ} (hs : s.IsW C k n)
    (low : 1 ≤ η * n * log (start p s.m))
    (small : 20000 * (c.enlarge * (η * n * log (start p s.m))) ≤ ε * s.b)
    (le : η ≤ δ)
    (hγ : ‖c.emb c.γ‖ ≤ (p:ℝ)^s.b)
    (h : ApproxBand c.obs n (start p s.m) D (C*k : ℝ) η) :
    Nonempty (c.Receipt s ε D δ) := by
  obtain ⟨F,hF,good⟩ := h
  obtain ⟨x,hx,hx'⟩ := @bundleW _ _ _ c _ _ (s.kx_le.trans s.ky_lt.le) _ F hF low
  apply receipt_eq hs.kx x (hx.trans small)
  apply (good.relax (start_pos p s.m).le le).mono
  rintro q _ g
  obtain ⟨v,rfl⟩ := FinPlace.p_surjective (K := ℚ) q
  obtain ⟨z,hz,cheap,precise⟩ := g v rfl
  apply (hx' z hz cheap (c.trace v.p) _).trans small
  apply near _ _ _ hγ (precise.trans_eq _)
  rw [neg_mul,rpow_neg (start_pos ..).le, ← Nat.cast_mul, ← Nat.cast_mul]
  rw [rpow_natCast, start, ← pow_mul, hs.b]
  ring_nf

theorem Often.testedW (h : c.Often) {z : Store} {B : Blocks p}
    (g : c.Accepts z B) :
    TestedW z.arsenal B := by
  obtain ⟨D,hD,g⟩ := g
  apply Store.testedW
  intro C k hC hk ε he N
  have hC' : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  obtain ⟨δ,hδ,g⟩ := g ε he
  obtain ⟨η,hη,le,small⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
        η * (20000 * c.enlarge * (100 * log p)) ≤ ε * C * k := by
    have e := c.enlarge_pos
    have lp := log_pos (p_one p)
    let R := 20000 * c.enlarge * (100 * log p)
    have hr : 0 < R := by unfold R; positivity
    exact ⟨min δ (ε*C*k/R), by positivity, min_le_left ..,
      (le_div_iff₀ hr).mp (min_le_right ..)⟩
  obtain ⟨n,hn,o⟩ := h D (C*k : ℝ) η hD (by positivity) hη N
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨n, hn, fun M => ?_⟩
  have tt := (tendsto_log_atTop.comp (start_top p)).const_mul_atTop
    (mul_pos hη hn')
  obtain ⟨m,hband,prep,low,gamma,mm,Mm,Big⟩ := (o.and_eventually
    (g.and ((tt.eventually (eventually_ge_atTop 1)).and
      (((tendsto_pow_atTop_atTop_of_one_lt (p_one p)).eventually
        (eventually_ge_atTop ‖c.emb c.γ‖)).and
          ((eventually_ge_atTop 2).and
            ((eventually_ge_atTop M).and (eventually_ge_atTop (C*k*n)))))))).exists
  obtain ⟨s,rfl,hs⟩ := Stage.exists_W hC hk (by omega : 0 < n) mm
  have kx : s.kx + s.m ≤ s.b := by
    have hm : s.m ≤ s.b - s.ky := by
      rw [hs.ky]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    rw [hs.kx]
    exact (Nat.le_sub_iff_add_le' s.ky_lt.le).mp hm
  have hγ : ‖c.emb c.γ‖ ≤ (p:ℝ)^s.b :=
    gamma.trans (pow_le_pow_right₀ (p_one p).le (by omega))
  have ready := prep s rfl (by rw [hs.b,sq]; gcongr) kx
  refine ⟨s,Mm,hs,ready (receiptW hs low ?_ le hγ hband).some⟩
  rw [hs.b,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,log_start]
  linarith only [mul_le_mul_of_nonneg_right small
    (show (0 : ℝ) ≤ n * s.m by positivity)]

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

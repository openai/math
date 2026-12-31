module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Kiosk
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchGridAsymptotic

/-!
# Parameter estimates for upper tiles

Lists sampled for scanner capture use at most `capacity` points per
tile; this number is *fixed* before the microscopic regime goes to
infinity. `fare` is error per leaf (quoted as fraction of the ideal
leaf price); `cap` here is rank budget as number of samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open Real Filter _root_.Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (h : Chassis c) (m : Micro)

abbrev Booths (g : ℕ) (L d : ℝ) := Fin g → Fin (⌊L/d⌋₊ + 1)

def capacity (g : ℕ) (L d : ℝ) := Fintype.card (Booths g L d)

def fare (δ : ℝ) (l : m.Leaf) : ℝ := toll h m l (m.fee δ l)

def budget (W δ : ℝ) := max (kiosk h m W (capacity h.g W δ)) 1

lemma fare_nonneg {δ : ℝ} (hd : 0 ≤ δ) (l : m.Leaf) : 0 ≤ fare h m δ l := by
  unfold fare toll; cases l <;> simp only [Micro.fee] <;> positivity

structure Funded (q : Gears) (x : Chip) (ε δ W : ℝ) : Prop where
  delta : 0 < δ
  tile : 0 < W
  small : δ ≤ m.M ^ (0.001 : ℝ)
  side : W ≤ m.M ^ (0.001 : ℝ)
  error : ∑ l, fare h m δ l ≤ ε
  rank : ∀ ℓ, ArchGrid.Side m ℓ →
    capacity h.g (ArchGrid.scale q x m * ℓ) W * budget h m W δ ≤
      (1+ε) * ArchGrid.factor q x m ℓ

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
end
end

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh
open Real Filter _root_.Topology
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c)
namespace Count


variable {I : Type} {U : UFrame I} {n : I → Micro} (hn : BigMicro U n)

include hn

private lemma tiny :
    Tendsto (fun i => (n i).M ^ (-0.001 : ℝ)) U.f (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.001)).comp hn

private lemma price (W δ : ℝ) (hp : 0 < W) :
    Tendsto (fun i => budget h (n i) W δ) U.f (𝓝 ((1+W/√(2*π))^h.g)) := by
  have norm : Tendsto (fun i => (√(1-(n i).lg⁻¹))⁻¹) U.f (𝓝 1) := by
    simpa using ((hn.lg.inv_tendsto_atTop.const_sub 1).sqrt.inv₀ (by simp))
  have e := (tiny hn).const_mul (capacity h.g W δ : ℝ)
  have t := norm.mul
    (((((e.const_add W).div_const (√(2*π))).const_add 1).pow h.g).mul
      (((e.div_const (√(2*π))).const_add 1).pow (Fintype.card (Option c.Osc))))
  have one : 1 ≤ (1+W/√(2*π))^h.g := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  simpa only [mul_zero, add_zero, zero_div, one_pow, mul_one, one_mul,
    budget, kiosk, max_eq_left one] using t.max (tendsto_const_nhds (x := (1:ℝ)))


omit hn in
private lemma workers_ct (c : ClockData Leg) (m : Micro) :
    Fintype.card (c.WorkerRow m) ≤
      Fintype.card c.Variant *
        (Fintype.card c.Summand * (m.trunc * m.trunc ^ m.trunc)) := by
  unfold ClockData.WorkerRow Micro.Recut
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe]
  gcongr
  exact m.card_recuts_le

private lemma error (δ : ℝ) :
    Tendsto (fun i => ∑ l, fare h (n i) δ l) U.f
      (𝓝 (3 * (((Fintype.card h.ScannerRow : ℝ) + 1) * δ))) := by
  have hs : Tendsto (fun i => fare h (n i) δ none) U.f
      (𝓝 (3 * (((Fintype.card h.ScannerRow : ℝ) + 1) * δ))) := by
    have e := (tiny hn).const_add δ
    rw [add_zero] at e
    exact (e.const_mul _).const_mul _
  have hw : Tendsto (fun i => ∑ l, fare h (n i) δ (some l)) U.f (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
    change ∀ᶠ i in U.f, dist (∑ _l : (n i).Worker,
      3 * (((Fintype.card (c.WorkerRow (n i)) : ℝ)+1) * (0+(n i).M ^ (-0.001 : ℝ)))) 0 < ε
    simp only [zero_add, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Micro.card_worker, dist_zero_right, norm_eq_abs]
    have ct := Eventually.of_forall (f := U.f) fun i => workers_ct c (n i)
    growth unfold [Micro.trunc] [hn.scale,ct,he]
  simp_rw [Fintype.sum_option]
  simpa using hs.add hw

open ArchGrid

private lemma micro (q : Gears) (g : h.g = q.g) (x : Chip)
    (ε δ W : ℝ) (hd : 0 < δ) (hw : 0 < W)
    (ht : 3 * (((Fintype.card h.ScannerRow : ℝ) + 1) * δ) < ε)
    (hk : (√(2*π)/W+1)^h.g < 1+ε) :
    ∀ᶠ i in U.f, Funded h (n i) q x ε δ W := by
  have vol : ∀ᶠ i in U.f, ∀ L, Side (n i) L →
      capacity h.g (scale q x (n i)*L) W * budget h (n i) W δ ≤
        (1+ε) * factor q x (n i) L := by
    refine U.eventually_forall.mpr fun L => Ultrafilter.eventually_imp.mpr fun hs => ?_
    have t := (cover_count hn hs q x hw).mul
      ((price h hn W δ hw).div_const ((W/√(2*π))^h.g))
    have E : (1 + W / √(2*π)) / (W/√(2*π)) = √(2*π)/W + 1 := by field_simp
    rw [one_mul, ←div_pow, E] at t
    filter_upwards [hs, t.eventually (gt_mem_nhds hk)] with i hi hprice
    simp only [g] at hprice
    rw [g]
    refine (div_le_iff₀ (factor_pos _ _ _ hi.pos)).mp ?_
    refine le_trans ?_ hprice.le
    change (Fintype.card (CoverTile q x (n i) (L i) W) : ℝ) * _ / _ ≤ _
    apply le_of_eq
    rw [div_mul_eq_mul_div, mul_assoc _ ((W/√(2*π))^_), mul_div_cancel₀ _ (by positivity)]
  have big : Tendsto (fun i => (n i).M ^ (0.001:ℝ)) U.f atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hn
  filter_upwards [vol, (error h hn δ).eventually (gt_mem_nhds ht),
    big.eventually (eventually_ge_atTop δ), big.eventually (eventually_ge_atTop W)]
    using fun i a b c d => ⟨hd, hw, c, d, le_of_lt b, a⟩

end Count

public theorem funded (q : Gears) (g : h.g = q.g) (x : Chip)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ W, ∀ᶠ m in comap Micro.M atTop, Funded h m q x ε δ W := by
  have t₁ := (tendsto_id (x := 𝓝 (0:ℝ))).const_mul
    ((Fintype.card h.ScannerRow : ℝ)+1) |>.const_mul (3:ℝ)
  have t₂ := ((tendsto_const_nhds (x := √(2*π)) |>.div_atTop
    (tendsto_id (x := atTop))).add_const 1).pow h.g
  simp only [mul_zero, zero_add, one_pow] at t₁ t₂
  obtain ⟨δ,ht,hd⟩ := ((t₁.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds he) |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨W,hk,hw⟩ := ((t₂.eventually
    (gt_mem_nhds (show 1 < 1+ε by linarith))).and (eventually_gt_atTop 0)).exists
  exact ⟨δ,hd,W,mem_iff_ultrafilter.mpr fun U hu =>
    Count.micro h (U := ⟨U⟩) (n := id) (tendsto_iff_comap.mpr hu) q g x ε δ W hd hw ht hk⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh

module
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
public import OAI.NumberTheory.RankCircuits.XL.North.Chill

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

lemma via_late (x : QB) : ∀ᶠ p in cofinite, ‖via p x‖ ≤ 1 := by
  let E := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : NumberField E := ⟨⟩
  let y : E := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ _⟩
  filter_upwards [cofinite_row.mp (B.diag_late y)] with p hp
  have h := B.norm_le_iff.mp (B.mem_int.mp hp) (E.val.toRingHom : Emb E)
  rw [B.diag_apply, liftAir_some] at h
  exact h

lemma via_eq_late {x : QB} (hx : x ≠ 0) : ∀ᶠ p in cofinite, ‖via p x‖ = 1 := by
  filter_upwards [via_late x, via_late x⁻¹] with p h h'
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr hx))] at h'
  exact le_antisymm h h'

lemma good_late (K : Type) [Field K] [NumberField K] : ∀ᶠ p in cofinite, Good K p := by
  obtain ⟨x,hx⟩ := Emb.generator K
  have he (a b : Emb K) : ∀ᶠ p in cofinite, ‖via p (b x - a x)‖ < 1 → b = a := by
    by_cases h : b = a
    · simp [h]
    exact (via_eq_late (sub_ne_zero.mpr (hx.ne h))).mono fun _ he hl => (hl.ne he).elim
  filter_upwards [cofinite_large (Module.finrank ℚ K),
    eventually_all.mpr (fun a : Emb K => via_late (a x)),
    eventually_all.mpr (fun a => eventually_all.mpr (he a))] with p hl ha hp
  refine ⟨hl, fun g hg a => hp a _ ?_⟩
  rw [Emb.smul_apply, map_sub, via_loc]
  exact (mem_inertia_iff p).mp hg _ (ha a)

lemma Good.under (h : Good L p) (f : K →+* L) : Good K p where
  large := by
    rw [← Emb.card]
    refine lt_of_le_of_lt ?_ h.large
    rw [← Emb.card]
    exact Fintype.card_le_of_surjective (Emb.comp · f) (fun a => a.extend f)
  fixed g hg a := by
    obtain ⟨b,rfl⟩ := a.extend f
    rw [← Emb.smul_comp, h.fixed g hg b]

namespace Spot
variable (v : Spot K (some p))

lemma norm_p : ‖(p.val : v.F)‖ = (p.val : ℝ)⁻¹ := by
  rw [← v.norm_embed, map_natCast]
  exact North.norm_p p

lemma norm_p_pos : 0 < ‖(p.val : v.F)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)

lemma norm_p_lt_one : ‖(p.val : v.F)‖ < 1 := by
  rw [← v.norm_embed, map_natCast]
  exact North.norm_p_lt_one p

lemma pi_mass : v.mass v.pi = (v.size : ℝ)⁻¹ := by
  simp [mass, size, norm_p]

lemma one_lt_size : 1 < v.size :=
  one_lt_pow₀ p.prop.one_lt v.deg_pos.ne'

lemma p_le_size : p.val ≤ v.size :=
  le_self_pow₀ p.prop.one_lt.le v.deg_pos.ne'

end Spot

namespace Good
variable (h : Good K p) (v : Spot K (some p))
include h

lemma inertia_embed (x : v.F) : ∀ g ∈ inertia p, g (v.embed x) = v.embed x := by
  intro g hg
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [Spot.embed_read]
  simpa only [airLoc_some, h.fixed g hg] using (x.equiv g v.rep).symm

lemma norm_zpow {x : v.F} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖(p.val : v.F)‖ ^ n := by
  simp only [← v.norm_embed, map_natCast]
  exact unram_zpow ((map_ne_zero _).mpr hx) (h.inertia_embed v x)

lemma factor (x : v.Fˣ) :
    ∃ (n : ℤ) (u : v.Fˣ), ‖(u : v.F)‖ = 1 ∧ x = v.pi ^ n * u := by
  obtain ⟨n,hn⟩ := h.norm_zpow v x.ne_zero
  exact ⟨n,x / v.pi ^ n, by simp [← hn], by simp⟩

lemma bound {x : v.F} : ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(p.val : v.F)‖ := by
  refine ⟨?_, fun hx => hx.trans_lt v.norm_p_lt_one⟩
  simp only [← v.norm_embed, map_natCast]
  exact unram_bound (h.inertia_embed v x)

lemma boundB {x : B K (some p)} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p.val : ℝ)⁻¹ := by
  apply B.norm_le_spots.mpr
  intro w
  rw [← w.norm_p, ← h.bound w]
  exact (B.norm_le_spots.mp le_rfl w).trans_lt hx

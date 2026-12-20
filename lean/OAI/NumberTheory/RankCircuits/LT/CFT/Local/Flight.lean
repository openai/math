module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Apply
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

namespace Local

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v)

lemma index : (t.NSpotU h).range.index = t.stretch v := by
  by_cases hs : t.Split v
  · rw [Flight.stretch, ite_eq_left hs, Subgroup.index_eq_one, MonoidHom.range_eq_top]
    exact fun x ↦ ⟨Spot.mapU _ h x, Units.ext (by
      simpa [Flight.stretch, hs] using t.NSpot_map h x)⟩
  rw [Flight.stretch, ite_eq_right hs]
  refine index_of_cycle p (Spot.map _ h) (Spot.map_norm _ h) (Spot.map_algebraMap _ h)
    (t.localσ h hs) (fun x => by rw [t.localσ_apply, t.localJob_i]) t.d ?_ ?_ (t.NSpot h) ?_
  · intro j k e
    exact Fin.ext (by simpa [t.localσ_order, Nat.mod_eq_of_lt]
      using pow_inj_mod.mp e)
  · rw [w.finrank, v.finrank, t.deg h, Flight.stretch, ite_eq_right hs]
  · intro x
    have hp (j : ℕ) : (t.localσ h hs ^ j) x = (t.localJob h hs)^[j] x := by
      induction j with
      | zero => rw [pow_zero]; rfl
      | succ j ih => rw [Function.iterate_succ_apply', ← ih, pow_succ', ← t.localσ_apply]; rfl
    rw [t.nonsplit_norm h hs, Finset.prod_range]
    simp_rw [hp]

lemma units_norm
    (disc : ∀ y : w.Fˣ, ∃ j : ℤ, ‖(y : w.F)‖ = (p.val : ℝ)⁻¹ ^ j)
    (x : v.F) (hx : ‖x‖ = 1) :
    ∃ y : w.F, t.NSpot h y = x ∧ ‖y‖ = 1 := by
  let H := (t.NSpotU h).range
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have ob (x : v.Fˣ) (m : ℤ) (e : ‖(x : v.F)‖ = (p.val : ℝ)⁻¹ ^ m)
      (hx : x ∈ H) : (t.stretch v : ℤ) ∣ m := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨j, ej⟩ := disc y
    change ‖t.NSpot h y‖ = _ at e
    rw [t.norm_NSpot, ej] at e
    refine ⟨j, (zpow_right_strictAnti₀ (by positivity) (inv_lt_one_of_one_lt₀ hp)).injective ?_⟩
    rw [mul_comm, zpow_mul, zpow_natCast, e]
  have val (j : ℤ) : ‖((v.pi ^ j : v.Fˣ) : v.F)‖ = (p.val : ℝ)⁻¹ ^ j := by
    rw [Units.val_zpow_eq_zpow_val, Spot.coe_pi, norm_zpow, ← map_natCast (algebraMap ℚ_[p] v.F),
      norm_algebraMap', Padic.norm_p]
  have yes {j : ℤ} (h : (t.stretch v : ℤ) ∣ j) : v.pi ^ j ∈ H := by
    obtain ⟨i, rfl⟩ := h
    rw [zpow_mul, zpow_natCast]
    exact H.zpow_mem ⟨_, t.NSpotU_pi ‹_›⟩ _
  have sd : t.stretch v ≠ 0 := by
    unfold Flight.stretch
    split
    · exact one_ne_zero
    · exact t.prime.ne_zero
  have top : H ⊔ Subgroup.zpowers v.pi = ⊤ := by
    rw [← Subgroup.index_eq_one]
    apply mul_left_cancel₀ sd
    rw [mul_one]
    nth_rw 1 [← span_relIndex H v.pi (t.stretch v) (fun j ↦ ⟨ob _ j (val j), yes⟩)]
    rw [← Subgroup.relIndex_sup_left, Subgroup.relIndex_mul_index le_sup_left]
    exact index t h
  let a : v.Fˣ := Units.mk0 x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
  have aH : a ∈ H := by
    have m : a ∈ H ⊔ Subgroup.zpowers v.pi := top ▸ trivial
    obtain ⟨u, hu, _, ⟨j, rfl⟩, e⟩ := Subgroup.mem_sup.mp m
    rw [← e]
    refine H.mul_mem hu (yes (ob u⁻¹ j ?_ (H.inv_mem hu)))
    have : ‖(a : v.F)‖ = 1 := hx
    rw [← mul_one ‖_‖, ← this, ← norm_mul, ← Units.val_mul, ← e, inv_mul_cancel_left, val]
  obtain ⟨y, ey⟩ := aH
  have e : t.NSpot h y = x := Units.ext_iff.mp ey
  refine ⟨_, e, (pow_left_inj₀ (norm_nonneg _) zero_le_one sd).mp ?_⟩
  rw [← t.norm_NSpot h, e, hx, one_pow]

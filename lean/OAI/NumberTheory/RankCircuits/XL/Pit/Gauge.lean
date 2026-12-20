module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Ring

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Loop
variable (L : Loop p)

lemma pn : (p : ℕ) * L.e ≠ 0 := mul_ne_zero p.2.ne_zero L.ne

def q := (exists_radical p (pn L)).choose

lemma spec : L.q ^ ((p : ℕ)*L.e) = (p : ℕ) := (exists_radical p (pn L)).choose_spec

lemma q_ne : L.q ≠ 0 := nonzero_radical (pn L) L.spec
lemma q_pos : 0 < ‖L.q‖ := norm_pos_iff.mpr L.q_ne

lemma q_lt : ‖L.q‖ < 1 := by
  by_contra! h
  have := one_le_pow₀ h (n := (p : ℕ)*L.e)
  rw [← norm_pow,L.spec] at this
  exact (norm_p_lt_one p).not_ge this

lemma cut_μ {a : F p} (ha : a ≠ 0) : ‖μ a - 1‖ = ‖L.q‖ ^ L.cut := by
  have pe : L.cut * ((p : ℕ)-1) = (p : ℕ)*L.e := by rw [cut,L.size]; ring
  apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    (Nat.sub_ne_zero_of_lt p.2.one_lt)).mp
  rw [μ_dist ha, ← pow_mul, pe, ← norm_pow,L.spec]

lemma anti : StrictAnti (fun n : ℤ => ‖L.q‖ ^ n) := zpow_right_strictAnti₀ L.q_pos L.q_lt

lemma qp : (L.q ^ (p : ℕ)) ^ L.e = (p : ℕ) := by rw [← pow_mul,L.spec]

lemma qp_fix (g : L.H) : g.val (L.q ^ (p : ℕ)) = L.q ^ (p : ℕ) := by
  rw [tame_action g.property.1 L.tame L.qp,g.property.2,ZMod.val_zero,pow_zero,one_mul]

lemma qn_fix {n : ℤ} (hn : ((p : ℕ) : ℤ) ∣ n) (g : L.H) : g.val (L.q^n) = L.q^n := by
  obtain ⟨m,rfl⟩ := hn
  rw [zpow_mul,zpow_natCast,map_zpow₀,L.qp_fix]

lemma fixed_norm {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x) :
    ∃ n : ℤ, ‖x‖ = ‖L.q‖ ^ (((p : ℕ) : ℤ) * n) := by
  obtain ⟨n,hn⟩ := L.norm_e hx h
  refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) L.ne).mp ?_⟩
  rw [hn,zpow_mul,zpow_natCast, ← zpow_natCast _ L.e, ← zpow_mul,mul_comm n,
    zpow_mul,zpow_natCast, ← pow_mul, ← norm_pow,L.spec]

lemma fixed_dvd {x : QL p} {n : ℤ} (h : ∀ g : L.H, g.val x = x)
    (he : ‖x‖ = ‖L.q‖ ^ n) : ((p : ℕ) : ℤ) ∣ n := by
  obtain ⟨m,hm⟩ := L.fixed_norm (norm_pos_iff.mp (he.symm ▸ zpow_pos L.q_pos n)) h
  exact ⟨m,L.anti.injective (he.symm.trans hm)⟩

lemma fixed_extract {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x)
    {r : ℝ} (hr : 0 ≤ r) (he : ‖x‖ = r ^ (p : ℕ)) :
    ∃ n : ℤ, r = ‖L.q‖ ^ n := by
  obtain ⟨n,hn⟩ := L.fixed_norm hx h
  rw [he,mul_comm _ n,zpow_mul,zpow_natCast] at hn
  exact ⟨n, (pow_left_inj₀ hr (zpow_nonneg (norm_nonneg _) _) p.2.ne_zero).mp hn⟩

def lamp := hue p (tau p) L.q

lemma lamp_prim : IsPrimitiveRoot L.lamp L.e := by
  have he : L.lamp ^ (p : ℕ) = small p (via p (zeta L.e)) := by
    rw [lamp, ← hue_pow,hue_radical (tau_mem p) L.tame L.qp,tame_tau _ L.tame]
    exact root_one (primitive_small_zeta L.tame).pow_eq_one
  have prim : IsPrimitiveRoot (L.lamp ^ (p : ℕ)) L.e := by
    rw [he]
    exact primitive_small_zeta L.tame
  constructor
  · apply (frobenius (kL p) p).injective
    rw [map_one,map_pow,frobenius_def,prim.pow_eq_one]

  · exact fun n hn => prim.dvd_of_pow_eq_one _ (by rw [pow_right_comm,hn,one_pow])

lemma match_fixed {x : QL p} {n : ℤ} (hn : ((p : ℕ) : ℤ) ∣ n) (hx : ‖x‖ = ‖L.q‖ ^ n) :
    ∃ y, ‖y‖ = ‖x‖ ∧ ‖x-y‖ < ‖x‖ ∧ ∀ g : L.H, g.val y = y := by
  let t := L.q ^ n
  have tp : 0 < ‖t‖ := by dsimp [t]; rw [norm_zpow]; exact zpow_pos L.q_pos n
  have te : ‖x‖ = ‖t‖ := hx.trans (norm_zpow _ _).symm
  have hu : ‖x/t‖ = 1 := by rw [norm_div, te, div_self tp.ne']
  obtain ⟨m,hm,h⟩ := residue_torsion p ((small_ne_zero p).mpr hu)
  obtain ⟨z,hz,hz'⟩ := lift_root p h hm
  have zn := norm_of_root p (level_ne_zero hm) hz'
  refine ⟨z*t, by rw [norm_mul,zn,one_mul,te], ?_, fun g => ?_⟩
  · have := (small_eq_iff p hu.le zn.le).mp hz.symm
    rw [div_sub' (norm_pos_iff.mp tp), mul_comm t z,norm_div,div_lt_one tp] at this
    exact this.trans_eq te.symm
  · rw [map_mul, inertia_root p g.property.1 hz' hm, L.qn_fix hn]

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit

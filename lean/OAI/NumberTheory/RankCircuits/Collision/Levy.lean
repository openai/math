/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.ChartSlot
public import OAI.NumberTheory.RankCircuits.Assembly.Harvest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Chart
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Window Por Collision ScaleSeq St

private lemma density_st {t : Slot} {y : ℝ} (L : HasSt t.a (Real.exp y))
    (R : HasSt t.b (Real.exp y)) :
    HasSt (t.nu / t.mu) (Real.exp (-y)) := by
  rw [Real.exp_neg]
  have p := (Real.exp_pos y).ne'
  have l := L.inv p
  have r := R.inv p
  have k : t.b⁻¹ ≤ t.nu / t.mu ∧ t.nu / t.mu ≤ t.a⁻¹ := by
    rw [le_div_iff₀ t.mu_pos,div_le_iff₀ t.mu_pos]
    simpa only [mul_comm _ t.mu, div_eq_mul_inv] using t.nu_bounds
  trop only [l,r,k]

variable {D : Dial} (C : Chart D)

abbrev prime : HPrime := std C.p.1

@[internal] def levy (ε : ℝˢ) (a : D.Arc) :=
  std C.q.α / ε * (std C.r.α / ε) *
    hitDim (C.lowSlot ε a) (C.highSlot ε a) C.prime / C.mesh.ℓ



theorem levy_rate {ε : ℝˢ} (he : 0 < ε) {a : D.Arc} (h : C.Hit a)
    (n : ℤ) (hy : HasSt (C.hi a) (C.y n a)) :
    HasSt (C.levy ε a) (C.rate a n) := by
  let t := C.highSlot ε a
  have len : t.ell = C.mesh.ℓ :=
    (congrArg HB.ell (C.highSlot_I h)).trans (C.high_ell a)
  have p : C.prime.log = std (logp C.p.1) := by standardize; rfl
  have dens : HasSt (t.nu / t.mu) (Real.exp (- C.y n a)) := by
    have z : HasSt (C.hi a + C.mesh.ℓ) (C.y n a) := by trop only [hy,C.mesh.short]
    apply density_st
    · rw [Slot.a,C.highSlot_I h,high,fence.a C.mesh.short.1]
      exact ((near_real.mpr hy).map Real.continuous_exp.continuousAt).almost
    · rw [Slot.b,C.highSlot_I h,high,fence.b C.mesh.short.1]
      exact ((near_real.mpr z).map Real.continuous_exp.continuousAt).almost
  unfold rate
  convert (HasSt.of_std _).mul ((HasSt.of_std _).mul dens) using 1
  rw [levy,hitDim,p,Slot.mu,len,(C.low_sub h).2.2,(C.high_sub h).2.2,C.q.slot_t he,C.r.slot_t he,
      ← C.q.amp_α, ← C.r.amp_α, std_mul, std_mul, std_mul]
  have p₁ : 0 < std C.r.amp := std_strictMono C.r.amp_pos
  have p₂ : 0 < C.mesh.ℓ := C.mesh.short.1
  field_simp

  dsimp only [t]
  ring

lemma step (n : ℤ) : n < n + ppow C.p := by unfold ppow; split <;> omega

end OAI.NumberTheory.RankCircuits.Assembly.Chart

namespace OAI.NumberTheory.RankCircuits.Collision.Compass
open NSA HX Growth Square Window Assembly Por Igneous ScaleSeq
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable (C : Chart R.dial) {a : R.dial.Arc}

lemma grove_well (a : R.dial.Arc) : (C.grove a).Well ξ := R.well _ _

lemma hit_pair (h : C.Hit a) :
    z.main.Pairing (C.lowSlot ε a) (C.highSlot ε a) C.prime (std (ppow C.p)) := by
  obtain ⟨n,e⟩ := C.exists_rise a
  obtain ⟨l,r⟩ := C.tags R.tangent.1 h n e
  rw [show ppow C.p = (n+ppow C.p-n).toNat by omega]
  exact l.pairing r (C.step n) ((R.grove_well C a).zone R.arc.2.1) (by trop [R.tangent]) z

lemma hit_sectors (h : C.Hit a) :
    Sector ξ ε (C.lowSlot ε a) ∧ Sector ξ ε (C.highSlot ε a) := by
  obtain ⟨n,e⟩ := C.exists_rise a
  obtain ⟨l,r⟩ := C.tags R.tangent.1 h n e
  exact ⟨l.sector (R.grove_well _ _),r.sector (R.grove_well _ _)⟩



lemma arc_width : Size C.mesh.ℓ ξ := by
  have hp := C.mesh.hd
  shadow_part ℝˢ at hp
  change Size (std C.mesh.d / (R.dial.n:ℝˢ)) ξ
  trop [R.arc_size,R.dial.large]

lemma dial_mod : (QS 10000).Mod (R.dial.n:ℝˢ) := by trop [R.arc_size,R.arc,R.dial.large]

lemma fee_rate (h : C.Hit a) (n : ℤ) (hy : HasSt (C.hi a) (C.y n a)) :
    HasSt (z.main.G.ofReal C.q.α / z.main.G.res ε *
      (z.main.G.ofReal C.r.α / z.main.G.res ε) *
      (z.main.Lens (C.lowSlot ε a) (C.highSlot ε a) C.prime).dim /
      z.main.G.res C.mesh.ℓ) (C.rate a n) := by
  have he := R.tangent
  have hp := R.arc
  have hw := R.arc_width C
  have s := R.hit_sectors C h
  have hl : Size C.prime.log 1 := (C.grove a).log
  suffices HasSt (z.main.G.res (C.levy ε a)) (C.rate a n) by
    rw [z.main.dim_Lens (R.hit_pair C h)]
    rw [Chart.levy, Scale.res_div, Scale.res_mul, Scale.res_mul, Scale.res_div, Scale.res_div,
        Scale.res_std, Scale.res_std] at this
    · exact this
    all_goals trop
  have k := C.levy_rate he.1 h n hy
  rtrop only [k]

end OAI.NumberTheory.RankCircuits.Collision.Compass

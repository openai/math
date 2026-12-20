module
public import OAI.NumberTheory.RankCircuits.Crystal.Ice
public import OAI.NumberTheory.RankCircuits.Crystal.Wrap
public import OAI.NumberTheory.RankCircuits.EC.Guard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Deck
local notation "G" => Grid J.d

lemma wrap_buoy {a : r.page.Pole} (dry : J.Buoy a.val) {y} (hy : y ∈ J.main) :
    r.Wrap 1 y (r.lamp a y) := by
  refine wrap_lamp a fun t => r.p.teq.mpr ?_
  have base := dry.add_left (J.main.nsmul_mem hy J.d)
  have ht := grid_main t.property
  change v _ = _
  rw [lamp,E.halo_v,(base.add_left ht).delta r.test,(dry.add_left ht).delta r.test,
    base.delta r.test,dry.delta r.test]
  simp

def lamp₀ := r.lamp r.pin

lemma local_main {y} (hy : y ∈ E.level J.d) : y ∈ J.main := E.level_mono J.d_dvd hy

lemma wrap₀ {y} (hy : y ∈ E.level J.d) : r.Wrap 1 y (r.lamp₀ y) :=
  r.wrap_buoy J.b_buoy (local_main hy)

namespace Winter
variable {r} (w : Winter r)
open scoped SumMist

variable {y : Pt}

lemma mainF (hy : y ∈ E.level J.d) : w.F y ∈ E.level J.d :=
  (E.auto_level w.σ).mpr hy

def lamp₁ (y) := r.lamp (r.frostPin w.σ r.pin) (w.F y)

lemma wrap₁ (hy : y ∈ E.level J.d) : r.Wrap 1 (w.F y) (w.lamp₁ y) :=
  r.wrap_buoy (J.b_buoy.auto w.σ) (local_main (w.mainF hy))

def corr (y : Pt) (t : G) :=
  r.lamp₀ y t ^ r.q.val / w.lamp₁ y (w.pi t)

lemma corr_bubble (hy : y ∈ E.level J.d) (t) : r.Bubbly (w.corr y t) := by
  apply bubbly_div _ ((w.wrap₁ hy).unit _)
  symm
  have e : w.σ (r.lamp₀ y t) = w.lamp₁ y (w.pi t) := E.auto_halo (w.pi_val t).symm _ _
  rw [←e]
  exact w.frost _ (J.halo_mem (J.main_full (grid_main t.property))
      J.b_full (J.full.nsmul_mem (J.main_full (local_main hy)) _))
    (r.p.ble.mp ((r.wrap₀ hy).unit t).down)

def N := ((r.q.val:ℤ)+1-w.tr).toNat

lemma N_spec :
    0 < w.N ∧ w.N < 2*r.q.val ∧ (w.N:ℤ) = r.q.val+1-w.tr := by
  have q : (11:ℤ) ≤ r.q.val := by exact_mod_cast r.eleven
  have lo : -(r.q.val:ℤ)+1 < w.tr :=
    by linarith only [q,w.hasse,sq_nonneg (w.tr+3)]
  have hi : w.tr < (r.q.val:ℤ) :=
    by linarith only [q,w.hasse,sq_nonneg (w.tr-3)]
  unfold N
  omega

lemma vN : ε^16 ≤ v w.N := by
  obtain ⟨pos,hi,_⟩ := w.N_spec
  by_cases dvd : r.q.val ∣ w.N
  · rw [Nat.eq_of_dvd_of_lt_two_mul pos.ne' dvd hi,r.vq,r.size]
  · rw [(World.v_nat_unit ..).mpr dvd]
    exact pow_le_one₀ r.small.1.le r.small.2.le

lemma vert_deep (hy : y ∈ E.level J.d) : r.Deep (w.vert y) :=
  w.char y (J.main_full (local_main hy))

lemma vert_grid (hy : y ∈ E.level J.d) :
    ∃ c : G, w.vert y = c.val - w.N • y ∧
      w.vert (w.F y) = (w.pi c).val - w.N • w.F y := by
  have h : w.vert y + w.N • y ∈ grid J.d := by
    rw [←natCast_zsmul, w.N_spec.2.2]
    have eq : w.vert y + ((r.q.val:ℤ)+1-w.tr) • y =
        (w.tr-1) • (w.F y-y) - (w.F (w.F y) - w.F y) := by unfold vert;module
    rw [eq]
    exact (grid _).sub_mem ((grid _).zsmul_mem (E.drift_grid _ hy) _)
      (E.drift_grid _ (w.mainF hy))
  refine ⟨⟨_,h⟩,(add_sub_cancel_right ..).symm,?_⟩
  simp [pi_val,vert]

variable {U n : ℕ}

lemma pi_effect (s : r.Span U) (hn : n ≤ U^2) :
    Effect r.pin w.pi n r.q.val (U^60) := by rw [w.pi_eq]; exact w.frost.effect s hn

lemma corr_pow (hy : y ∈ E.level J.d) (s : r.Span U) (hn : n ≤ U^2) :
    (r.soft n).Fr (U^80) (fun t => w.corr y t ^ w.N) := by
  obtain ⟨c,hc,fc⟩ := w.vert_grid hy
  have top := ((r.wrap₀ hy).pow w.N).div (Wrap.wrap_chi r c)
  have bot := ((w.wrap₁ hy).pow w.N).div (Wrap.wrap_chi r (w.pi c))
  have top' := (top.fr_deep s hn (by rw [←neg_sub,←hc];exact (w.vert_deep hy).neg)).pow r.q.val
  have bot' := bot.fr_deep s hn (by rw [←neg_sub,←fc];exact (w.vert_deep (w.mainF hy)).neg)
  refine ((top'.div
    (bot'.pull ((w.pi_effect s hn).current ?_))
    (fun t => bot.unit _)).inflate ?_).congr fun t => ?_
  · simp only
    spade [s,hn,w.N_spec.2.1]
  · simp only [smul_eq_mul]
    spade [s,hn,w.N_spec.2.1]
  · simp only [Function.comp_apply,Pi.pow_apply,corr,div_pow,w.chi_pi]
    rw [div_div_div_cancel_right₀ (pow_ne_zero _ ((Grid.chi _).ne_zero t c)), pow_right_comm]

lemma tr_bd : w.tr.natAbs ^ 2 ≤ 4*r.q.val ∧ w.tr ^ 2 ≤ 4*(r.q.val:ℤ) := by
  have h := (le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 1)).trans w.hasse
  refine ⟨?_,h⟩
  zify
  rwa [sq_abs]

lemma cross (hy : y ∈ E.level J.d) (s : r.Span U) (hn : n ≤ U^2)
    {h} (hh : r.Wrap 1 (w.F y) h) :
    (r.soft n).Fr (U^80)
      (fun t => h (w.bar t) / (h (w.tr • t) * (w.lamp₁ y (w.pi t))⁻¹)) := by
  obtain ⟨a,b,p⟩ := (effect_id _).diag (w.pi_effect s hn)
  have inv := (w.wrap₁ hy).inv
  rw [← neg_one_smul ℤ (w.F y)] at inv
  have low : 2*w.tr^2*1 + ((w.tr.natAbs^2*1:ℕ):ℤ) + 2 ≤ ((U^10:ℕ):ℤ) := by
    spade [s,w.tr_bd]
  have h := hh.split a b (hh.pull w.tr) inv low (j:=5) (by decide)
  have hp := p (U^10) 5 (by change _ < J.d^2;spade [s]) (by change _ < J.d^2;spade [s])
  refine ((h.pull hp).inflate (by spade [s])).congr fun t => ?_
  rw [w.bar_apply]
  simp [sub_eq_add_neg]

theorem bridge (hy : y ∈ E.level J.d) (s : r.Span U) (hn : n ≤ U)
    {d h g} (hh : r.Wrap 1 y h) (hg : r.Wrap d (w.F y) g) :
    (r.soft (24*n+n)).Fr (d+U^100)
      (fun t => r.s^(24*n) * (h (w.bar t) / g t)) := by
  obtain ⟨y,rfl⟩ := w.F.surjective y
  have hy := (E.auto_level _).mp hy
  have en : 24*n+n ≤ U^2 := by
    rw [← Nat.succ_mul]
    change 25*n ≤ _
    spade [s,hn]
  have c := w.cross hy s en hh
  have f := (r.wrap₀ hy).pow r.q.val
  have u := (((hh.pull w.tr).div f).div hg).fr_deep s en (w.vert_deep hy)
  have b := recover_root (n:=n) (w.corr_bubble hy) w.vN (w.corr_pow hy s en)
  refine (((c.mul b).mul u).inflate ?_).congr fun t => ?_
  · rw [add_comm _ d,add_assoc d,add_assoc d,add_assoc d,add_left_comm _ d]
    apply Nat.add_le_add_left
    spade [s,hn,w.tr_bd]
  · simp only [Pi.mul_apply,corr]
    field_simp [hh.ne, hg.ne, (r.wrap₀ hy).ne,(w.wrap₁ hy).ne]

lemma bar_effect (s : r.Span U) (hn : n ≤ U^2) :
    Effect r.pin w.bar n r.q.val (U^100) := by
  have eq : w.b.size (star w.b.gen) = r.q.val := by rw [Burst.size_star,Burst.size_gen]
  rw [←eq]
  exact w.effect s hn (eq.trans_le s.2.1)

theorem join {m k : ℤ} {i j d e l h f g}
    (hy : y ∈ E.level J.d) (s : r.Span U) (hn : n ≤ U)
    (hh : r.Wrap d y h) (hf : r.Wrap e (m • y) f) (hg : r.Wrap l (k • w.F y) g)
    (ilo : 2*m^2*d+e+2 ≤ (i:ℕ)) (jlo : 2*k^2*d+1+2 ≤ (j:ℕ))
    (hi : i < J.d^2) (hj : j < J.d^2) :
    (r.quad (24*n+n)).Fr (i,j*r.q.val+l+U^110)
      (fun t => r.s^(24*n) * (h (m • t.1 + k • w.bar t.2) / (f t.1 * g t.2))) := by
  have en : 24*n+n ≤ U^2 := by rw [← Nat.succ_mul]; change 25*n ≤ _; spade [s,hn]
  obtain ⟨a,b,p⟩ := (effect_id r.pin).pair (w.bar_effect s en)
  have hy := (E.level _).zsmul_mem hy k
  have u := r.wrap₀ hy
  have h₁ := (hh.split a b hf u ilo jlo).pull (p i j hi hj)
  rw [← map_zsmul] at hg
  have h₂ := w.bridge hy s hn u hg
  refine ((h₁.mul (h₂.pull (pull_snd (d:=0)).soft)).inflate ?_).congr fun t => ?_
  · rw [Prod.mk_add_mk,mul_one,add_zero,add_zero,add_add_add_comm]
    exact ⟨le_rfl,Nat.add_le_add le_rfl (by spade [s])⟩
  · simp only [Pi.mul_apply,Function.comp_apply,id_eq]
    field_simp [hf.ne,hg.ne,u.ne]

end Winter
end Rain
end OAI.NumberTheory.RankCircuits.Crystal

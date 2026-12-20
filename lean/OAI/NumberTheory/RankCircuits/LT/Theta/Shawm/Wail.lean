module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Damp
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Shade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

variable (f : t.J v → ℂ)

@[no_expose] def wail (g : GL2 v.F) (x : t.J v) :=
  let δ := (det g).val
  if g.c = 0 then
    t.swell v g.d * (t.chirp v (g.b / g.d / δ) x * f (t.ι v g.d⁻¹ * x))
  else
    (t.swell v g.c / t.strike v 1) * (t.chirp v (g.a / g.c / δ) x *
      t.whirl v g.c (fun y => t.chirp v (g.d / g.c) y * f y) x)

lemma wail_small {g : GL2 v.F} (hc : g.c = 0) :
    t.wail v f g = fun x =>
      t.swell v g.d * (t.chirp v (g.b / g.d / (det g).val) x * f (t.ι v g.d⁻¹ * x)) :=
  funext fun _ => ite_eq_left hc

lemma wail_big {g : GL2 v.F} (hc : g.c ≠ 0) :
    t.wail v f g = fun x =>
      (t.swell v g.c / t.strike v 1) * (t.chirp v (g.a / g.c / (det g).val) x *
        t.whirl v g.c (fun y => t.chirp v (g.d / g.c) y * f y) x) :=
  funext fun _ => ite_eq_right hc

lemma wail_one : t.wail v f 1 = f := by
  rw [wail_small _ _ _ one_c]
  simp [chirp,swell_one]

lemma wail_diag (u : v.Fˣ) (g : GL2 v.F) :
    t.wail v f (diagA u * g) = t.wail v f g := by
  have e (a b : v.F) : u.val * a / b / (u.val * (det g).val) = a / b / (det g).val := by
    field_simp
  funext x
  simp [wail,e]

lemma bottom_ne {g : GL2 v.F} (hc : g.c = 0) : g.d ≠ 0 := by
  intro h
  exact (det g).ne_zero (by rw [val_det,h,hc]; ring)

lemma wail_up (u : v.F) (g : GL2 v.F) (x : t.J v) :
    t.wail v f (upper u * g) x = t.chirp v (u / (det g).val) x * t.wail v f g x := by
  have e (a b : v.F) (hb : b ≠ 0) :
      t.chirp v ((a + u * b) / b / (det g).val) x =
        t.chirp v (u / (det g).val) x * t.chirp v (a / b / (det g).val) x := by
    simp only [chirp,← AddChar.map_add_eq_mul]
    congr 1
    field_simp; ring
  by_cases hc : g.c = 0
  · simp [wail,hc,e _ _ (bottom_ne _ hc)]
    ring
  · simp [wail,hc,e _ _ hc]
    ring

variable {t v f}

lemma Reed.wail (hf : t.Reed v f) (g : GL2 v.F) : t.Reed v (t.wail v f g) := by
  by_cases hc : g.c = 0
  · rw [wail_small _ _ _ hc]
    let u := t.ιU v (Units.mk0 _ (inv_ne_zero (bottom_ne _ hc)))
    exact ((hf.scale u).mul (t.chirp_lc v _)).const_mul _
  rw [wail_big _ _ _ hc]
  exact (((hf.mul (t.chirp_lc v _)).whirl hc).mul (t.chirp_lc v _)).const_mul _


lemma phase_big {g : GL2 v.F} (hc : g.c ≠ 0) (ha : g.a ≠ 0) (z y : t.J v) :
    let δ := (det g).val
    t.chirp v (-(g.a / g.c / δ)⁻¹) (t.ι v δ⁻¹ * z + t.ι v g.c⁻¹ * y) *
      t.chirp v (g.d / g.c) y =
    t.chirp v (-g.c / g.a / δ) z * (t.ping v g.a z y * t.chirp v (g.b / g.a) y) := by
  intro δ
  simp only [chirp,ping_def,← AddChar.map_add_eq_mul]
  congr 1
  rw [q_add,cross_left,cross_right,map_mul,map_mul,q_ι,q_ι]
  have hn : δ ≠ 0 := (det g).ne_zero
  field_simp
  unfold δ
  rw [val_det]
  ring

lemma phase_small {g : GL2 v.F} (hc : g.c = 0) (ha : g.a ≠ 0) (z y : t.J v) :
    let δ := (det g).val
    t.ping v δ z (t.ι v g.d * y) * t.chirp v (g.b / g.d / δ) (t.ι v g.d * y) =
      t.ping v g.a z y * t.chirp v (g.b / g.a) y := by
  simp only [val_det,hc,mul_zero,sub_zero,chirp,ping_def,← AddChar.map_add_eq_mul]
  congr 1
  rw [cross_right,map_mul,q_ι]
  have hd := bottom_ne _ hc
  field_simp

variable [CFT.Post] (t v)

lemma prefactor_big {g : GL2 v.F} (hc : g.c ≠ 0) (ha : g.a ≠ 0) :
    t.swell v g.c / t.strike v 1 * t.strike v (g.a / g.c / (det g).val) =
      t.strike v (det g).val⁻¹ * (t.swell v g.a / t.strike v 1) := by
  rw [strike_swell _ _ (g.a / _ / _), strike_swell _ _ (det g).val⁻¹, div_mul_eq_mul_div,
      ← mul_assoc, ← swell_mul _ _ hc (div_ne_zero (div_ne_zero ha hc) (det g).ne_zero)]
  rw [show g.c * (g.a / g.c / (det g).val) = g.a * (det g).val⁻¹ by field_simp,
      swell_mul _ _ ha (inv_ne_zero (det g).ne_zero)]
  ring

lemma prefactor_small {g : GL2 v.F} (hc : g.c = 0) (ha : g.a ≠ 0) :
    t.swell v g.d * v.mass (g.d ^ 2) =
      t.strike v (det g).val⁻¹ * (t.swell v g.a / t.strike v 1) := by
  have hd := bottom_ne _ hc
  have h := t.strike_scale v (inv_ne_zero hd) (t.ιU v (Units.mk0 _ hd))
  change v.mass (t.q v (t.ι v g.d)) * t.strike v (g.d⁻¹ * t.q v (t.ι v g.d)) = _ at h
  rw [q_ι,show g.d⁻¹ * g.d^2 = g.d by field_simp,strike_swell _ _ g.d] at h
  rw [← mul_div_assoc, eq_div_iff (t.strike_ne v one_ne_zero),mul_comm (t.swell _ _),mul_assoc,
      h,strike_swell _ _ (det g).val⁻¹, mul_right_comm,
      ← swell_mul _ _ (inv_ne_zero (det g).ne_zero) ha,
      show (det g).val⁻¹ * g.a = g.d⁻¹ by rw [val_det,hc,mul_zero,sub_zero]; field_simp,
      ← strike_swell]

variable {t v}

lemma wail_flip_aux (hf : t.Reed v f) {g : GL2 v.F} (ha : g.a ≠ 0) (z : t.J v) :
    t.whirl v (det g).val (t.wail v f g) z =
      t.strike v (det g).val⁻¹ * t.wail v f (turn * g) z := by
  rw [wail_big _ _ _ (g:=turn*g) (by simpa)]
  simp only [mul_a,mul_c,mul_d,turn_a,turn_b,turn_c,turn_d,
    zero_mul,neg_one_mul,one_mul,zero_add,add_zero,map_mul,det_turn]
  rw [← mul_assoc]
  by_cases hc : g.c = 0
  · have hd := bottom_ne _ hc
    rw [← prefactor_small _ _ hc ha,wail_small _ _ _ hc,whirl_const_mul,
        hc,neg_zero,zero_div,zero_div,chirp,zero_mul,AddChar.map_zero_eq_one,one_mul,
        mul_assoc,whirl_def,whirl_def]
    conv_lhs => rw [t.scale_integral v (t.ιU v (Units.mk0 _ hd))]
    rw [show (t.ιU v (Units.mk0 _ hd)).val = t.ι v g.d by rfl,q_ι]
    congr 3
    funext y
    rw [← mul_assoc (t.ι v g.d⁻¹), ← map_mul,inv_mul_cancel₀ hd,map_one,one_mul,
        ← mul_assoc, phase_small hc ha, mul_assoc]
  rw [wail_big _ _ _ hc,whirl_const_mul,
      master _ _ (div_ne_zero (div_ne_zero ha hc) (det g).ne_zero)
        (hf.mul (t.chirp_lc v _)) hc,
      ← mul_assoc,prefactor_big _ _ hc ha,whirl_def]
  conv_rhs => rw [← integral_const_mul]
  congr 2
  funext y
  rw [← mul_assoc,phase_big hc ha]
  ring


lemma wail_flip (hf : t.Reed v f) (g : GL2 v.F) (z : t.J v) :
    t.whirl v (det g).val (t.wail v f g) z =
      t.strike v (det g).val⁻¹ * t.wail v f (turn * g) z := by
  by_cases ha : g.a = 0
  swap
  · exact wail_flip_aux hf ha z
  have hc : g.c ≠ 0 := fun h => (det g).ne_zero (by rw [val_det,ha,h]; ring)
  have tiny (k : GL2 v.F) : ∀ᶠ a in 𝓝 0, t.wail v f (upper a * k) = t.wail v f k := by
    filter_upwards [(hf.wail k).gag (det k).val] with a h
    funext x
    rw [wail_up]
    by_cases e : t.wail v f k x = 0
    · rw [e,mul_zero]
    rw [h x e,one_mul]
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((tiny g).and (tiny (turn * (turn * g))))
  obtain ⟨a,p,h⟩ := NormedField.exists_norm_lt v.F hr
  obtain ⟨w,q⟩ := sub (show a ∈ Metric.ball 0 r from by simpa)
  let j := upper a * g
  have detj : det j = det g := by simp [j]
  have ej : j.a ≠ 0 := by simpa [j,ha] using mul_ne_zero (norm_pos_iff.mp p) hc
  have ec : j.c ≠ 0 := by simpa [j]
  have jj : turn * (turn * j) = upper a * (turn * (turn * g)) := by
    ext <;> simp [j] <;> ring
  have e : t.wail v f (turn * j) = t.wail v f (turn * g) := by
    apply whirl_inj (hf.wail _) (hf.wail _) (det g).ne_zero
    funext y
    have s := wail_flip_aux hf (g:=turn * j) (by simpa) y
    have s' := wail_flip_aux hf (g:=turn * g) (by simpa) y
    rw [map_mul,det_turn,one_mul,detj,jj,q] at s
    rw [map_mul,det_turn,one_mul] at s'
    exact s.trans s'.symm
  simpa only [detj,e,show t.wail v f j = _ from w] using wail_flip_aux hf ej z

lemma Reed.law (hf : t.Reed v f) : t.Law v 1 (t.wail v f) where
  reed := hf.wail
  dia := t.wail_diag v f
  up a g x := by rw [mul_one,wail_up]
  flip g y := by rw [mul_one,wail_flip hf]

lemma wail_scalar (hf : t.Reed v f) (a : v.Fˣ) (g : GL2 v.F) (x : t.J v) :
    t.wail v f (g * scalar a) (t.ι v a * x) = t.swell v a * t.wail v f g x := by
  have h := (hf.law.right (scalar a)).scale (t.ιU v a) (b:=1)
    (by rw [one_mul,mul_one,det_scalar]; exact Units.ext (t.q_ι v a))
  have e := h.uniq (hf.law.const_mul (t.swell v a))
  refine congrFun (congrFun (e ?_) g) x
  funext y
  change t.wail v f (1 * scalar a) (t.ι v a * y) = t.swell v a * t.wail v f 1 y
  rw [one_mul,wail_one,wail_small _ _ _ (scalar_c _),scalar_b,scalar_d]
  dsimp only
  rw [← mul_assoc (t.ι v _),← map_mul,inv_mul_cancel₀ a.ne_zero,map_one]
  simp [chirp]

omit [CFT.Post] in
lemma wail_diagD (a : v.Fˣ) (x : t.J v) :
    t.wail v f (diagD a) x = t.swell v a * f (t.ι v a.val⁻¹ * x) := by
  rw [wail_small _ _ _ (diagD_c _)]
  simp [chirp]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT

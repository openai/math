module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Volume
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Defs
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Eis
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped ComplexConjugate MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Kernel

open Analytic Form Elliptic KCover

/-- Row differences. -/
@[ext]
structure Rows (M : ℕ) where
  r : ZMod M
  s : ZMod M
  hr : r ≠ 0
  hs : s ≠ 0

variable {M : ℕ}

instance : Neg (Rows M) where
  neg R := ⟨-R.r, -R.s, neg_ne_zero.mpr R.hr, neg_ne_zero.mpr R.hs⟩

@[simp] theorem Rows.neg_r (R : Rows M) : (-R).r = -R.r := rfl
@[simp] theorem Rows.neg_s (R : Rows M) : (-R).s = -R.s := rfl

/-- R−S=T, on rows. -/
structure SubRows (R S T : Rows M) : Prop where
  common : R.s = S.s
  left : T.r = R.r
  right : T.s = S.r

/-- R after slash by γ becomes S. -/
structure Slash (R S : Rows M) (γ : SL(2, ℤ)) : Prop where
  mem : γ ∈ Gamma0 M
  r : S.r = R.r * (γ 1 1 : ZMod M)
  s : S.s = R.s * (γ 1 1 : ZMod M)

variable [NeZero M]

theorem Rows.props (R : Rows M) (m : ℕ) : Rankin.EisProps m R.r R.s :=
  Rankin.properties m R.hr R.hs

section Coeff

variable (m : ℕ) (R : Rows M)

theorem smooth (b : Rankin.Bits m) :
    SmoothOn (fun z : ℍ => Rankin.P m R.r R.s z b) Set.univ := by
  intro z _
  suffices h : SmoothAt (fun z => Rankin.P m R.r R.s z b) z from h.comp regAt_upper_coe
  apply smoothAt_iff.mpr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos]
    with x hx using contDiffAt_pi.mp ((R.props m).contDiffP hx) b

theorem hol : HolOn (fun z : ℍ => Rankin.eis m R.r R.s z) Set.univ := by
  intro z _
  refine (holAt_iff.mpr (show AnalyticAt ℂ (Rankin.eis m R.r R.s) z from ?_)).comp regAt_upper_coe
  exact DifferentiableOn.analyticAt
    (s := {z : ℂ | 0 < z.im}) (fun _ hz =>
      ((R.props m).differentiableAt hz).differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)

/-- Eisenstein coefficient. -/
def F : Form ℍ :=
  ofFun (fun z => Rankin.eis m R.r R.s z) (hol m R).smoothOn

/-- Kernel coefficients in flat coordinates. -/
def K (b : Rankin.Bits m) : Form ℍ :=
  ofFun (fun z => Rankin.P m R.r R.s z b) (smooth m R b)

theorem KDeg (b) : (K m R b).HasDeg 0 := hasDeg_ofFun _
theorem FDeg : (F m R).HasDeg 0 := hasDeg_ofFun _

@[simp] theorem value_K (b) (z) : (K m R b).value z = Rankin.P m R.r R.s z b :=
  value_ofFun (by trivial)

@[simp] theorem value_F (z) : (F m R).value z = Rankin.eis m R.r R.s z :=
  value_ofFun (by trivial)

theorem bar_K (b) : bar (K m R b) = -K m R b := by
  apply (KDeg ..).bar.ext (KDeg ..).neg
  intro z _
  rw [value_bar, value_neg, value_K]
  exact (R.props m).conjP z.im_pos b

theorem value_tau' (b : Rankin.Bits m) (z : ℍ) : (tau b).value z = ∏ i, Rankin.v z (b i) := by
  rw [value_tau]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize b i = j
  fin_cases j <;> rfl

theorem d_K (b) :
    d (K m R b) = F m R * tau b * dz - bar (F m R * tau b * dz) := by
  apply Form.ext
  intro n q x hq
  rw [(KDeg ..).eval_d_deg_zero hq, eval_sub, eval_bar, eval_mul,
    ((FDeg ..).mul (tauDeg b)).eval_deg_zero hq.smoothAt, value_mul, value_F, value_tau',
    ← Algebra.smul_def, dz, zDeg.eval_d_deg_zero hq, ← map_smul, Ext.bar_ι, ← map_sub]
  let z := fun t => ((q t : ℍ) : ℂ)
  have hd : SmoothAt z x := regAt_upper_coe.comp hq.smoothAt
  have he := (((ContinuousLinearMap.proj b).hasFDerivAt.comp (z x)
    ((R.props m).contDiffP (q x).im_pos |>.differentiableAt (by simp) |>.hasFDerivAt)).comp x
      hd.differentiableAt.hasFDerivAt).fderiv
  congr 1
  simp only [Function.comp_def, value_K, value_zForm]
  refine he.trans (ContinuousLinearMap.ext fun w => ?_)
  rw [sub_apply, Cov.bar_apply]
  exact (R.props m).fderivP (q x).im_pos (fderiv ℝ z x w) b

variable {R} {R' : Rows M} {γ : SL(2, ℤ)}

set_option backward.isDefEq.respectTransparency.types false in
private theorem Slash.coeff (h : Slash R R' γ) (b) :
    mobiusPull γ (K m R b) =
      ∑ t, (∏ i, (γ (b i) (t i) : ℂ)) • K m R' t := by
  apply ((KDeg ..).pull _ _).ext (hasDeg_sum fun _ _ => (KDeg ..).smul _)
  intro z hz
  simp only [value_pull _ hz, value_sum, value_smul, value_K, h.r, h.s]
  exact (R.props m).slashP h.mem z b

end Coeff

section Upstairs

variable (m : ℕ) (R : Rows M)

/-- Eisenstein holomorphic top form. -/
def E : Form (KCover m) :=
  base m (F m R) * vol m

/-- Single-valued primitive. -/
def P : Form (KCover m) :=
  total (K m R)

theorem EDeg : (E m R).HasDeg (m+1) := by
  simpa only [zero_add, E] using (baseDeg (FDeg m R)).mul (volDeg m)

theorem PDeg : (P m R).HasDeg m := by
  simpa only [zero_add, P] using totalDeg _ (KDeg m R)

theorem bar_P : bar (P m R) = -P m R := by
  simp only [P, bar_total, bar_K]; exact map_neg total _

theorem d_P : d (P m R) = E m R - bar (E m R) := by
  simp only [P, d_total, d_K, E, vol_formula, bar_total]
  exact map_sub total _ _

private theorem dz_type : dz.HasType 1 0 :=
  hasType_d_ofFun (fun _ _ => regAt_upper_coe)

private theorem vol_type : (vol m).HasType (m+1) 0 := by
  have tp {n : ℕ} (x : Fin n → Form (KCover m)) (hx : ∀ i, (x i).HasType 1 0) :
      (tupleProd x).HasType n 0 := by
    induction n with
    | zero => simpa using hasType_one (X := KCover m)
    | succ n ih =>
      rw [tupleProd_succ, Nat.cast_succ, add_comm (n : ℤ)]
      exact (hx 0).mul (ih _ (fun i => hx i.succ))
  rw [add_comm]
  exact (dz_type.pull (fun _ _ => regAt_fst) _).mul (tp dt fun i =>
    hasType_d_ofFun (fun _ _ => regAt_snd.apply i))

private theorem EType : (E m R).HasType (m+1) 0 := by
  rw [← zero_add ((m : ℤ) + 1)]
  exact (baseDeg (FDeg ..)).type_zero.mul (vol_type m)

private theorem hproj_d_P : hproj (m+1) (d (P m R)) = E m R := by
  rw [d_P, map_sub, (EType ..).2.hproj_self, (EType ..).bar.2.hproj_eq,
    ite_eq_right (by omega), sub_zero]

theorem d_E : d (E m R) = 0 := by
  rw [E, d_mul, d_vol, mul_zero, add_zero, d_base]
  have h : (d (F m R)).HasType 1 0 := hasType_d_ofFun (hol m R)
  exact ((h.pull (fun _ _ => regAt_fst) _).mul (vol_type m)).eq_zero_of_dim
    (fun z _ => .inl (by rw [(pureDim_kCover m z).cdim_eq]; omega))

theorem E_mul (S : Rows M) : E m R * E m S = 0 :=
  ((EType ..).mul (EType ..)).eq_zero_of_dim
    (fun z _ => .inl (by rw [(pureDim_kCover m z).cdim_eq]; omega))

theorem P_rescale (a : Fin m → ℝ) :
    rescalePull a (P m R) = (∏ i, (a i : ℂ)) • P m R :=
  rescalePull_total ..

theorem E_rescale (a : Fin m → ℝ) :
    rescalePull a (E m R) = (∏ i, (a i : ℂ)) • E m R := by
  rw [E, vol_formula, rescalePull_total]

theorem E_neg : E m (-R) = (-1 : ℂ)^m • E m R := by
  have e : F m (-R) = (-1 : ℂ)^m • F m R := by
    apply (FDeg ..).ext ((FDeg ..).smul _)
    intro z _
    simp [(R.props m).neg z.im_pos]
  rw [E, E, e, map_smul, smul_mul_assoc]

variable {R} {S T : Rows M}

theorem P_sub (h : SubRows R S T) : P m R - P m S = P m T := by
  rw [P, P, P, ← map_sub]
  refine congrArg total (funext fun b => ?_)
  apply ((KDeg ..).sub (KDeg ..)).ext (KDeg ..)
  intro z _
  simp only [value_sub, value_K, h.common, ← h.left, ← h.right]
  exact congrFun ((T.props m).subP S.hs z.im_pos) b

theorem E_sub (h : SubRows R S T) : E m R - E m S = E m T := by
  simp only [← hproj_d_P, ← map_sub, P_sub m h]

end Upstairs

/-- Modular action and translations on the cover. -/
structure Transform (m : ℕ) (γ : SL(2, ℤ)) where
  f : KCover m → KCover m
  c : Fin m → Fin 2 → ℝ
  holAt (w) : HolAt f w
  z (w) : (f w).1 = γ • w.1
  t (w i) : (f w).2 i = w.2 i / denom γ w.1 + ((c i 0 : ℂ) * (f w).1 + c i 1)

variable {m : ℕ} {γ : SL(2, ℤ)}

abbrev Transform.pull (g : Transform m γ) : Form (KCover m) →ₐ[ℂ] Form (KCover m) :=
  pullGlobal g.f (fun w => (g.holAt w).smoothAt)

def deck (δ : Deck M m) : Transform m δ.γ :=
  ⟨δ.act, fun i j => δ.shift i j, δ.regAt_act, δ.fst_act, δ.snd_act⟩

def diamond (m : ℕ) (γ : SL(2, ℤ)) : Transform m γ where
  f w := (γ • w.1, fun i => w.2 i / denom γ w.1)
  c := 0
  holAt _ := ((regAt_smul_SL ..).comp regAt_fst).prodMk
    (regAt_pi.mpr fun i => (regAt_snd.apply i).div ((regAt_denom ..).comp regAt_fst)
      (denom_ne_zero _ _))
  z _ := rfl
  t _ _ := by simp

omit [NeZero M] in
theorem Rows.slash (R : Rows M) (h : γ ∈ Gamma1 M) : Slash R R γ := by
  obtain ⟨_, hd, hc⟩ := (Gamma1_mem ..).mp h
  exact ⟨hc, by rw [hd, mul_one], by rw [hd, mul_one]⟩

namespace Transform

variable (g : Transform m γ) {R S : Rows M}

theorem pull_base (b : Form ℍ) :
    g.pull (base m b) = base m (mobiusPull γ b) :=
  KCover.pull_base _ _ g.z _

theorem pull_P (h : Slash R S γ) :
    g.pull (P m R) = P m S :=
  pull_total _ _ _ g.z g.c g.t _ (h.coeff m)

set_option backward.isDefEq.respectTransparency.types false in
theorem pull_E (h : Slash R S γ) :
    g.pull (E m R) = E m S := by
  rw [← hproj_d_P, pull, pullGlobal,
    ← hproj_pull (fun w _ => g.holAt w), ← d_pull]
  change hproj _ (d (g.pull _)) = _
  rw [pull_P g h, hproj_d_P]

end Transform

end OAI.NumberTheory.Transcendence.MixedTate.Kernel

module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionGeometry
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.DiagonalKernel
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SmoothLayer
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SquareCycle

/-!
# Tracing the volume class

Given a one-step split trace on Kuga cohomology, as will be constructed
by the Kummer map, we prove it commutes with diamonds and has the
right normalization (nonzero rational on the volume class).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory UpperHalfPlane CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel Analytic Form KCover

variable {M : ℕ} (X : Model M)

namespace Fiber

open Square

variable (m : ℕ)

def w : KCover m := (UpperHalfPlane.I, 0)

def tau (M : ℕ) (z : Plane) : ℂ :=
  ((w m).1 : ℂ) * ((M * z.1 : ℝ) : ℂ) + z.2

def raw (M : ℕ) (z : Plane) : KCover (m+1) :=
  ((w m).1, Fin.snoc (w m).2 (tau m M z))

theorem raw_smooth (M : ℕ) (z) : SmoothAt (raw m M) z := by
  refine regAt_const.prodMk (regAt_pi.mpr fun i => ?_)
  induction i using Fin.lastCases
  · simp only [Fin.snoc_last]
    exact (regAt_const.mul (regAt_const.mul regAt_fst).ofReal).add regAt_snd.ofReal
  · simp only [Fin.snoc_castSucc]
    exact regAt_const

theorem raw_x (M : ℕ) (z) (j) :
    KCover.X (Fin.last m) j (raw m M z) = ![M * z.1, z.2] j := by
  exact flat_unique _ _ _ (by simp [raw, tau]) j

theorem smooth (z) : SmoothAt (X.unif ∘ raw m M) z :=
  (X.chart_unif _).regAt.comp (raw_smooth ..)

def sq : C(Plane,(X.kuga (m+1)).pt Qc) :=
  ⟨_, continuous_iff_continuousAt.mpr (fun z => (smooth X m z).continuousAt)⟩

theorem sq_eq (z) : sq X m z = X.lastChart (w m) (tau m M z) := rfl

theorem periodic : Periodic (sq X m) := by
  constructor <;> intro z <;>
    rw [sq_eq, sq_eq, X.lastChart_eq_iff, ← sub_eq_zero, ← map_sub, X.ker_exp]
  · refine ⟨1, 0, ?_⟩; simp [tau]; ring
  · refine ⟨0, 1, ?_⟩; simp [tau]

set_option backward.isDefEq.respectTransparency false in
theorem sq_pull :
    pullGlobal (sq X m) (smooth X m) (flatSlot X (Fin.last m)) =
      (M : ℂ) • (d Xp * d Yp) := by
  let p := pullGlobal (raw m M) (raw_smooth m M)
  have h (a) : pullGlobal (sq X m) (smooth X m) a = p (X.unifPull a) := by
    simp only [p, Model.unifPull, pullGlobal, ← pull_comp]; rfl
  have hx : p (XForm (Fin.last m) 0) = (M : ℂ) • Xp := by
    apply ((XDeg ..).pull ..).ext (XpDeg.smul _)
    intro z hz
    rw [value_pull _ hz, value_XForm, raw_x, value_smul, Xp_val]
    simp
  have hy : p (XForm (Fin.last m) 1) = Yp := by
    apply ((XDeg ..).pull ..).ext YpDeg
    intro z hz
    rw [value_pull _ hz, value_XForm, raw_x, Yp_val]
    rfl
  have hd (a) : p (d a) = d (p a) := (d_pull _).symm
  rw [h, unif_flatSlot, ν, dX, dX, map_mul, hd, hd, hx, hy, map_smul, smul_mul_assoc]

end Fiber

abbrev HK (m : ℕ) := Hs (X.kuga m)

variable (m : ℕ) {i j k : ℤ}

theorem pathConnected : PathConnectedSpace ((X.kuga m).pt Qc) :=
  (X.surj_unif m).pathConnectedSpace
    (continuous_iff_continuousAt.mpr (fun v => (X.chart_unif v).continuousAt))

def test : HK X (m+1) 2 →ₗ[ℂ] ℂ :=
  (Fiber.periodic X m).evalH.comp plain.toLinearMap

theorem test_rat {x} (h : RatH x) : ∃ r : ℚ, test X m x = r := by
  obtain ⟨a, ha⟩ := h.plain
  unfold test
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← ha]
  exact (Fiber.periodic X m).evalH_rat a

abbrev base : HK X m i →ₗ[ℂ] HK X (m+1) i := sp (X.init m).base

theorem test_base (x) : test X m (base X m x) = 0 := by
  change (Fiber.periodic X m).evalH (plain _) = 0
  rw [base, plain_sp]
  exact (Fiber.periodic X m).evalH_pull _ (X.unif (Fiber.w m))
    (fun _ => X.init_lastChart (Fiber.w m) _) _

abbrev slot [DrCmp] : HK X (m+1) 2 :=
  formH 2 (flatSlot X (Fin.last m))

theorem test_slot [DrCmp] : test X m (slot X m) = M :=
  (Fiber.periodic X m).evalH_area (Fiber.smooth X m) (d_flatSlot X (Fin.last m))
    (int_formH _ (d_flatSlot ..)) _ (Fiber.sq_pull ..)

/-! ## One-step trace -/

abbrev negLast : HK X (m+1) i →ₗ[ℂ] HK X (m+1) i :=
  sp (X.lastNeg m).base

abbrev diam (γ : Gamma0 M) : HK X m i →ₗ[ℂ] HK X m i :=
  sp (X.diamond m γ).base

theorem sm_sp_comp {A B C : SmFT ℚ} (f : A ⟶ B) (g : B ⟶ C) (x : Hs C.toSFT i) :
    sp (f ≫ g).base x = sp f.base (sp g.base x) :=
  sp_comp ..

theorem negLast_twice (x : HK X (m+1) i) : negLast X m (negLast X m x) = x := by
  rw [negLast, ← sm_sp_comp, Model.lastNeg_involutive, SmFT.id_base, sp_id]

theorem diam_neg (γ) (x : HK X (m+1) i) :
    diam X (m+1) γ (negLast X m x) = negLast X m (diam X (m+1) γ x) := by
  rw [negLast, diam, ← sm_sp_comp, ← sm_sp_comp, Model.lastNeg_diamond]

theorem diam_base (γ) (x : HK X m i) :
    diam X (m+1) γ (base X m x) = base X m (diam X m γ x) := by
  rw [base, diam, diam, ← sm_sp_comp, ← sm_sp_comp, Model.diamond_init]

theorem negLast_slot [DrCmp] : negLast X m (slot X m) = slot X m := by
  rw [negLast, slot, sp_formH _ _ (d_flatSlot ..), Model.lastNeg_base, scale_flatSlot]
  simp

theorem diam_slot [DrCmp] (γ) : diam X (m+1) γ (slot X m) = slot X m := by
  rw [diam, slot, sp_formH _ _ (d_flatSlot ..), Model.diamond_base, diamond_flatSlot]

/-- Split trace data, as obtained by Kummer. -/
structure SplitTrace where
  v : HK X (m+1) 2
  rat : RatH v
  span : ∀ {i j : ℤ} (e : i+2=j) {x : HK X (m+1) j}, negLast X m x = x →
    ∃ a b, x = base X m a + cup e (base X m b) v
  tr : ∀ {i j : ℤ}, i+2=j → HK X (m+1) j →ₗ[ℂ] HK X m i
  neg : ∀ {i j : ℤ} (e : i+2=j) x, tr e (negLast X m x) = tr e x
  kill : ∀ {i j : ℤ} (e : i+2=j) x, tr e (base X m x) = 0
  top : ∀ {i j : ℤ} (e : i+2=j) x, tr e (cup e (base X m x) v) = x

namespace SplitTrace

variable {X m} (s : SplitTrace X m)

theorem surjective (e : i+2=j) : Function.Surjective (s.tr e) :=
  fun x => ⟨_, s.top e x⟩

variable [NeZero M] [DrCmp]

/-- The volume is the top generator up to base and a nonzero rational. -/
theorem slot_decomp : ∃ a, ∃ c : ℚ, c ≠ 0 ∧ slot X m = base X m a + (c : ℂ) • s.v := by
  obtain ⟨a, b, he⟩ := s.span (zero_add 2) (negLast_slot X m)
  have := pathConnected X m
  obtain ⟨z, rfl⟩ := konst_surj b
  rw [show base X m (konst _ z) = konst _ z from sp_konst .., konst_cup] at he
  obtain ⟨r, hr⟩ := test_rat X m s.rat
  have h := test_slot X m
  rw [he, map_add, map_smul, test_base, zero_add, smul_eq_mul, hr] at h
  have hr0 := right_ne_zero_of_mul (h.symm ▸ (NeZero.ne (M : ℂ)) : z * (r : ℂ) ≠ 0)
  refine ⟨a, M / r, div_ne_zero (NeZero.ne _) (by exact_mod_cast hr0), ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, ← (eq_div_iff hr0).mpr h]
  exact he

theorem trace_slot (e : i+2=j) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x,
      s.tr e (cup e (base X m x) (slot X m)) = (c : ℂ) • x := by
  obtain ⟨a,c,h,he⟩ := s.slot_decomp
  refine ⟨c,h,fun x => ?_⟩
  rw [he, map_add, map_smul, map_add, map_smul, s.top, ← sp_cup, s.kill, zero_add]

theorem diam_v (γ) : ∃ a, diam X (m+1) γ s.v = base X m a + s.v := by
  obtain ⟨a,c,h,he⟩ := s.slot_decomp
  have hd := diam_slot X m γ
  rw [he, map_add, diam_base, map_smul] at hd
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast h
  refine ⟨(c : ℂ)⁻¹ • (a - diam X m γ a), ?_⟩
  apply smul_right_injective _ hc
  beta_reduce
  rw [smul_add, map_smul, smul_inv_smul₀ hc, map_sub]
  exact (eq_neg_add_iff_add_eq.mpr hd).trans (by abel)

theorem trace_diam (e : i+2=j) (γ) (x) :
    s.tr e (diam X (m+1) γ x) = diam X m γ (s.tr e x) := by
  have even (y : HK X (m+1) j) (hy : negLast X m y = y) :
      s.tr e (diam X (m+1) γ y) = diam X m γ (s.tr e y) := by
    obtain ⟨a,b,rfl⟩ := s.span e hy
    obtain ⟨c,h⟩ := s.diam_v γ
    rw [map_add, diam_base, map_add, s.kill, zero_add, sp_cup,
      diam_base, h, map_add, map_add, ← sp_cup, s.kill, zero_add, s.top,
      map_add, s.kill, zero_add, s.top]
  have h := even (x + negLast X m x) (by rw [map_add, negLast_twice, add_comm _ x])
  rw [map_add, diam_neg, map_add, s.neg, map_add, s.neg, map_add] at h
  apply smul_right_injective _ (NeZero.ne (2 : ℂ))
  simpa only [two_smul]

end SplitTrace

/-! ## Iterated trace -/

abbrev HY := Hs X.Y 1

abbrev Tall := HK X m (pen m)

abbrev penStep : pen m + 2 = pen (m+1) := by unfold pen; omega

def stem (b : QForm X.Y) : QForm (X.kuga m) :=
  QPull (X.kBase m) b * flatVolume X m

theorem stemDeg {b : QForm X.Y} (g : b.HasDeg 1) :
    (stem X m b).HasDeg (pen m) :=
  (g.pull ..).mul (flatVolumeDeg X)

theorem stem_closed {b : QForm X.Y} (h : d b = 0) : d (stem X m b) = 0 := by
  simp [stem, d_mul, ← QPull_d, h, d_flatVolume]

theorem stem_zero (b) : stem X 0 b = QPull (X.kBase 0) b := by
  rw [stem, flatVolume_zero, mul_one]

theorem stem_step (b) :
    stem X (m+1) b =
      QPull (X.init m).base (stem X m b) * flatSlot X (Fin.last m) := by
  have e : (X.init m).base ≫ X.kBase m = X.kBase (m+1) :=
    congrArg SmFT.Hom.base (X.init_kBase' m)
  rw [stem, stem, flatVolume_succ X (X.init m).base X.init_unif, map_mul,
    ← QPull_comp, e, mul_assoc]

/-- Split trace data in all dimensions. -/
def Tower := ∀ m, SplitTrace X m

namespace Tower

variable {X} (s : Tower X)

/-- Iterated trace, ending at degree 1. -/
def trace : ∀ m, Tall X m →ₗ[ℂ] HY X
  | 0 => sp (inv (X.kBase' 0)).base
  | m+1 => (trace m).comp ((s m).tr (penStep m))

theorem trace_zero (x) : s.trace 0 x = sp (inv (X.kBase' 0)).base x := by
  rw [trace]; rfl

theorem trace_pull (x) : s.trace 0 (sp (X.kBase 0) x) = x := by
  rw [trace_zero, ← Model.kBase'_base, ← sm_sp_comp, IsIso.inv_hom_id, SmFT.id_base, sp_id]

theorem trace_succ (x) : s.trace (m+1) x = s.trace m ((s m).tr (penStep m) x) := by
  rw [trace]; rfl

theorem surjective : Function.Surjective (s.trace m) := by
  induction m with
  | zero => exact fun x => ⟨_,s.trace_pull x⟩
  | succ m ih =>
    rw [trace]
    exact ih.comp ((s m).surjective _)

variable [NeZero M] [DrCmp]

theorem trace_diam (γ : Gamma0 M) (x) :
    s.trace m (diam X m γ x) = sp (X.diamondY γ) (s.trace m x) := by
  induction m with
  | zero =>
    have h : inv (X.kBase' 0) ≫ X.diamond 0 γ = X.diamondY' γ ≫ inv (X.kBase' 0) := by
      rw [← cancel_mono (X.kBase' 0)]
      simp
    rw [diam, trace_zero, ← sm_sp_comp, h, sm_sp_comp, trace_zero]
    rfl
  | succ m ih =>
    rw [trace_succ, SplitTrace.trace_diam, ih, trace_succ]

theorem trace_stem :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ b : QForm X.Y, d b = 0 →
      s.trace m (formH (pen m) (stem X m b)) = (c : ℂ) • formH 1 b := by
  induction m with
  | zero =>
    refine ⟨1,one_ne_zero,fun b hb => ?_⟩
    rw [stem_zero, ← sp_formH _ _ hb, trace_pull, Rat.cast_one, one_smul]; rfl
  | succ m ih =>
    obtain ⟨r, hr, he⟩ := ih
    obtain ⟨c, hc, h⟩ := (s m).trace_slot (penStep m)
    refine ⟨c*r,mul_ne_zero hc hr,fun b hb => ?_⟩
    rw [stem_step, trace_succ,
      ← cup_formH (penStep m) (flatSlotDeg ..) _ (d_flatSlot ..),
      ← sp_formH _ _ (stem_closed X m hb), h, map_smul, he b hb, Rat.cast_mul, mul_smul]
    rw [← QPull_d, stem_closed X m hb, map_zero]

end Tower

end OAI.NumberTheory.Transcendence.MixedTate.Zeta

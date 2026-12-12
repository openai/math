module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration

/-!
# A torus period

If X has a periodic smooth plot on the plane, we get a square
period map on H²(X). It kills pullbacks from a space on which the
plot becomes constant. It can be calculated in terms of forms:
if the form pulls back to `c dx ∧ dy`, the period is `c`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta.Square

open Analytic Form Betti

abbrev Plane := ℝ × ℝ

open Simplicial

def tri (i j : Fin 2) : (smoothSing Plane) _⦋2⦌ :=
  ⟨_, smooth_ofTimes (fun t => (t i, t j)) (fun _ _ =>
    (regAt_id.apply i).prodMk (regAt_id.apply j))⟩

abbrev s := tri 0 1
abbrev t := tri 1 0

theorem diag (z : simplex 1) :
    s.val (face 1 z) = t.val (face 1 z) := by
  change (times _ 0, times _ 1) = (times _ 1, times _ 0)
  rw [times_face, faceTM_coord, faceTM_coord]
  rfl

theorem up (z : simplex 1) :
    t.val (face 2 z) + (1,0) = s.val (face 0 z) := by
  change (times _ 1 + 1, times _ 0 + 0) = (times _ 0, times _ 1)
  simp only [times_face, faceTM_coord]
  change (0 + 1, times z 0 + 0) = (1, times z 0)
  simp

theorem across (z : simplex 1) :
    s.val (face 2 z) + (0,1) = t.val (face 0 z) :=
  congrArg Prod.swap (up z)

variable {X : Type} [TopologicalSpace X]

def Periodic (f : C(Plane,X)) : Prop :=
  (∀ z, f (z + (1,0)) = f z) ∧ ∀ z, f (z + (0,1)) = f z

def measure (f : C(Plane,X)) : (cochain ℂ X).E 2 →ₗ[ℂ] ℂ where
  toFun a := Betti.eval 2 rfl a (f.comp s.val) - Betti.eval 2 rfl a (f.comp t.val)
  map_add' := by simp; intros; abel
  map_smul' := by simp [mul_sub]

variable {f : C(Plane,X)}

theorem Periodic.measure_d (p : Periodic f) (a : (cochain ℂ X).E 1) :
    measure f ((cochain ℂ X).d (by rfl) a) = 0 := by
  have d0 : (f.comp s.val).comp (face 0) = (f.comp t.val).comp (face 2) :=
    ContinuousMap.ext (fun z => (congrArg f (up z).symm).trans (p.1 _))
  have d1 : (f.comp s.val).comp (face 1) = (f.comp t.val).comp (face 1) :=
    ContinuousMap.ext (fun z => congrArg f (diag z))
  have d2 : (f.comp t.val).comp (face 0) = (f.comp s.val).comp (face 2) :=
    ContinuousMap.ext (fun z => (congrArg f (across z).symm).trans (p.2 _))
  simp [measure, Betti.eval_d, altSum, Fin.sum_univ_three, d0, d1, d2,
    -ContinuousMap.comp_assoc]
  abel

namespace Periodic

variable (p : Periodic f)

include p

def evalAdd : cohom ℂ X 2 →+ ℂ :=
  (cochain ℂ X).desc (measure f) (fun _ _ _ _ => map_add ..) (by
    intro a ha
    obtain ⟨b, rfl⟩ := ha.exists_d_eq (show (1 : ℤ)+1=2 from rfl)
    exact p.measure_d b)

theorem evalAdd_cl {a : (cochain ℂ X).E 2} (ha : (cochain ℂ X).Cycle a) :
    p.evalAdd ((cochain ℂ X).cl a) = measure f a :=
  Cx.desc_cl _ _ _ ha

def evalH : cohom ℂ X 2 →ₗ[ℂ] ℂ where
  __ := p.evalAdd
  map_smul' c x := by
    obtain ⟨a, ha, rfl⟩ := Cx.cl_surj x
    change p.evalAdd (c • _) = c • p.evalAdd _
    rw [← Cx.cl_smul c ha, p.evalAdd_cl (ha.smul c), map_smul, p.evalAdd_cl ha]

theorem evalH_cl {a : (cochain ℂ X).E 2} (ha : (cochain ℂ X).Cycle a) :
    p.evalH ((cochain ℂ X).cl a) =
      Betti.eval 2 rfl a (f.comp s.val) - Betti.eval 2 rfl a (f.comp t.val) :=
  p.evalAdd_cl ha

theorem evalH_rat (x : cohom ℚ X 2) :
    ∃ r : ℚ, p.evalH ((post _ (algebraMap ℚ ℂ).toAddMonoidHom).H 2 x) = r := by
  obtain ⟨a, ha, rfl⟩ := Cx.cl_surj x
  erw [Cx.Hom.H_cl _ ha, p.evalH_cl (ha.map _), eval_post, eval_post, ← map_sub]
  exact ⟨_, rfl⟩

theorem evalH_pull {Y : Type} [TopologicalSpace Y] (g : C(X,Y)) (y : Y)
    (hy : ∀ z, g (f z) = y) (x : cohom ℂ Y 2) :
    p.evalH ((Betti.pull ℂ g).H 2 x) = 0 := by
  obtain ⟨a, ha, rfl⟩ := Cx.cl_surj x
  have he : g.comp (f.comp s.val) = g.comp (f.comp t.val) :=
    ContinuousMap.ext (fun _ => (hy _).trans (hy _).symm)
  erw [Cx.Hom.H_cl _ ha, p.evalH_cl (ha.map _), Betti.eval_pull, Betti.eval_pull, he, sub_self]

theorem evalH_form [Plots X] (hf : ∀ z, SmoothAt f z)
    {x : cohom ℂ X 2} {a : Form X} (ha : d a = 0)
    (h : (restrictSmooth ℂ _).H 2 x = integralClass 2 a) :
    p.evalH x = integrate s (pullGlobal f hf a) - integrate t (pullGlobal f hf a) := by
  obtain ⟨b, hb, rfl, hb'⟩ := exists_integral_rep ha h
  rw [p.evalH_cl hb, ← integrate_smoothMap, ← integrate_smoothMap]
  exact congrArg₂ _ (eval_of_integral hb' _ _) (eval_of_integral hb' _ _)

end Periodic

def Xp : Form Plane := ofFun (fun z => z.1) (fun _ _ => regAt_fst.ofReal)

def Yp : Form Plane := ofFun (fun z => z.2) (fun _ _ => regAt_snd.ofReal)

theorem XpDeg : Xp.HasDeg 0 := hasDeg_ofFun _
theorem YpDeg : Yp.HasDeg 0 := hasDeg_ofFun _

theorem Xp_val (z) : Xp.value z = z.1 := value_ofFun (by trivial)
theorem Yp_val (z) : Yp.value z = z.2 := value_ofFun (by trivial)

abbrev shift (u : Plane) : Form Plane →ₐ[ℂ] Form Plane :=
  pullGlobal (· + u) (fun _ => regAt_id.add regAt_const)

theorem shift_x (u) : shift u Xp = Xp + (u.1 : ℂ) • 1 := by
  apply (XpDeg.pull ..).ext (XpDeg.add (hasDeg_one.smul _))
  intro z hz
  erw [value_pull _ hz, value_add, Form.value_smul]
  simp [Xp_val, hz]

theorem shift_y (u) : shift u Yp = Yp + (u.2 : ℂ) • 1 := by
  apply (YpDeg.pull ..).ext (YpDeg.add (hasDeg_one.smul _))
  intro z hz
  erw [value_pull _ hz, value_add, Form.value_smul]
  simp [Yp_val, hz]

def prim := Xp * d Yp

theorem d_prim : d prim = d Xp * d Yp := by simp [prim, d_mul]

theorem shift_prim (u) : shift u prim = prim + (u.1 : ℂ) • d Yp := by
  have hd : shift u (d Yp) = d Yp := by
    trans d (shift u Yp)
    · exact (d_pull _).symm
    rw [shift_y, map_add, map_smul, d_one, smul_zero, add_zero]
  rw [prim, map_mul, shift_x, hd, add_mul, smul_mul_assoc, one_mul]

abbrev bd (j : Fin 3) := (smoothSing Plane).δ (n := 1) j

theorem endY (i : Fin 2) :
    Yp.value ((bd 2 t).val (vertex i)) = i.val := by
  rw [Yp_val]
  change (times (face 2 (vertex i)) 0 : ℂ) = _
  rw [times_face, faceTM_coord]
  change (times (vertex i) 0 : ℂ) = _
  fin_cases i <;> simp

theorem edgeY : integrate (bd 2 t) (d Yp) = 1 := by
  rw [integrate_d, Fin.sum_univ_two, integrate_zero_dim, integrate_zero_dim]
  change _ * Yp.value ((bd 2 t).val (face 0 (vertex 0))) +
    _ * Yp.value ((bd 2 t).val (face 1 (vertex 0))) = 1
  simp [face_vertex, endY]

theorem area :
    integrate s (d Xp * d Yp) - integrate t (d Xp * d Yp) = 1 := by
  have d0 : integrate (bd 0 s) prim = integrate (bd 2 t) prim + 1 := by
    trans integrate (bd 2 t) (shift (1,0) prim)
    · exact (integrate_pullGlobal _ _ up _).symm
    simp [shift_prim, edgeY]
  have d1 : bd 1 s = bd 1 t :=
    Subtype.ext (ContinuousMap.ext diag)
  have d2 : integrate (bd 0 t) prim = integrate (bd 2 s) prim := by
    trans integrate (bd 2 s) (shift (0,1) prim)
    · exact (integrate_pullGlobal _ _ across _).symm
    simp [shift_prim]
  unfold bd at *
  rw [← d_prim, integrate_d, integrate_d, Fin.sum_univ_three, Fin.sum_univ_three,
    d0, d1, d2]
  norm_num
  abel

theorem Periodic.evalH_area (p : Periodic f) [Plots X] (hf : ∀ z, SmoothAt f z)
    {x : cohom ℂ X 2} {a : Form X} (ha : d a = 0)
    (h : (restrictSmooth ℂ _).H 2 x = integralClass 2 a)
    (c : ℂ) (e : pullGlobal f hf a = c • (d Xp * d Yp)) :
    p.evalH x = c := by
  rw [p.evalH_form hf ha h, e, map_smul, map_smul, ← smul_sub, area, smul_eq_mul, mul_one]

end OAI.NumberTheory.Transcendence.MixedTate.Zeta.Square

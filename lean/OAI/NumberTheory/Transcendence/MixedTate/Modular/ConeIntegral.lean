module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SmoothLayer
public import OAI.NumberTheory.Transcendence.Geo.An.PlotFunctor
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Cone integration and the regulator formula

Suppose a singular class b in a cone is represented by a smooth differential
form with no term on the edge. Then the difference b − conj b can be calculated
by pulling a primitive to the edge. Here the cone is of a formal sum of scheme
maps, so we work directly in cells.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Cell Cx

variable {X Y : SchFT ℚ} {i j : ℤ}

section Cochains

variable (P : (SchFT ℚ)ᵒᵖ ⥤ Cx)

def monoTerm (i : ℤ) :
    (P.obj (op X)).E i →+ ((S X).coh P).E i :=
  (cohSingleIso P X).inv.f i

theorem monoTerm_val (x : (P.obj (op X)).E i) :
    (monoTerm P i x).val () i = x := cohSingleIso_inv_apply ..

theorem monoTerm_ext {x y : ((S X).coh P).E i}
    (h : x.val () i = y.val () i) : x = y :=
  (iso_bijective (cohSingleIso P X) i).1 h

variable (f : S X ⟶ S Y)

theorem lead_ext {x y : ((Cell.cone f).coh P).E i}
    (a : x.val (.inr ()) i = y.val (.inr ()) i)
    (b : x.val (.inl ()) (i-1) = y.val (.inl ()) (i-1)) :
    x = y :=
  (iso_bijective (cohConeIso P f) i).1
    (fiber.ext (monoTerm_ext P a) (monoTerm_ext P b))

def lead (i : ℤ) (x : (P.obj (op Y)).E i) : ((Cell.cone f).coh P).E i :=
  (cohConeIso P f).inv.f i (fiber.mk (monoTerm P i x) 0)

theorem lead_inr (x : (P.obj (op Y)).E i) :
    (lead P f i x).val (.inr ()) i = x := monoTerm_val ..

theorem lead_inl (x : (P.obj (op Y)).E i) :
    (lead P f i x).val (.inl ()) (i-1) = 0 := rfl

theorem lead_nat {Q} (α : NatX P Q) (x : (P.obj (op Y)).E i) :
    ((Cell.cone f).cohNat α).f i (lead P f i x) = lead Q f i ((α.app (op Y)).f i x) := by
  apply lead_ext <;> simp
  · rw [lead_inr, lead_inr]
  · rw [lead_inl, lead_inl, map_zero]

theorem primitive_lead (e : i+1=j)
    (x : (P.obj (op Y)).E i)
    (h : ((Cell.cone f).coh P).Cycle (lead P f j ((P.obj _).d e x)))
    (g : ((S X).coh P).Cycle ((pull P f).f i (monoTerm P i x))) :
    ((Cell.cone f).coh P).cl (lead P f j ((P.obj _).d e x)) =
      coneδ P f e (((S X).coh P).cl ((pull P f).f i (monoTerm P i x))) := by
  apply (iso_qiso (cohConeIso P f) j).1
  rw [Cx.Hom.H_cl _ h, cohConeIso_coneδ, fiber.δ_cl e g,
    cl_eq_cl (h.map _) (fiber.cycle_δ_mk e g), bdry_iff e]
  refine ⟨fiber.mk (monoTerm P i x) 0, ?_⟩
  rw [lead, iso_inv_hom_apply]
  apply fiber.ext
  · simp [monoTerm]
  · simp

end Cochains

open Kernel Elliptic Analytic Form Betti

attribute [local instance] met

abbrev smoothCx := smoothVia (SFT.anPlotFunctor Qc) ℂ
abbrev smoothRes := viaRestrictSmooth (SFT.anPlotFunctor Qc) ℂ

variable {A : CellQ}

def smoothRestrict : H A i →ₗ[ℂ] (A.coh smoothCx).H i :=
  (A.cohNat smoothRes).HLinear (A.cohNat_linear (viaRestrictSmooth_linear _ _ ℂ)) i

theorem smoothRestrict_injective (h : ∀ a, Smooth (A.X a).π) :
    Function.Injective (smoothRestrict (A := A) (i := i)) :=
  (A.qiso_cohNat (fun a => qiso_restrictSmooth ℂ ((A.X a).pt Qc)) i).1

abbrev smoothConj : NatX smoothCx smoothCx :=
  SS.viaPost _ (starRingEnd ℂ).toAddMonoidHom

theorem smoothRestrict_bar (x : H A i) :
    smoothRestrict (barH x) = (A.cohNat smoothConj).H i (smoothRestrict x) :=
  sqH (by rfl) x

theorem smoothRestrict_delta {B : CellQ} (f : A ⟶ B) (e : i+1=j) (x : H A i) :
    smoothRestrict (delta f e x) =
      coneδ smoothCx f e (smoothRestrict x) :=
  (DFunLike.congr_fun ((coneLES_nat _ f smoothRes).comm_δ e) x).symm

def smInt (i : ℤ) : QForm X →ₗ[ℂ] (smoothCx.obj (op X)).E i :=
  integralCochain i

theorem d_smInt (e : i+1=j) (a : QForm X) :
    (smoothCx.obj (op X)).d e (smInt i a) = smInt j (Form.d a) :=
  d_integralCochain e a

theorem cycle_smInt (i : ℤ) {a : QForm X} (ha : Form.d a = 0) :
    (smoothCx.obj (op X)).Cycle (smInt i a) :=
  cycle_integralCochain i ha

theorem smoothConj_smInt (i : ℤ) (a : QForm X) :
    (smoothConj.app (op X)).f i (smInt i a) = smInt i a.bar :=
  (integralCochain_bar i a).symm

theorem smInt_map (f : X ⟶ Y) (i : ℤ) (a : QForm Y) :
    (smoothCx.map f.op).f i (smInt i a) = smInt i (QPull f a) := by
  have hf (x) : SmoothAt (f.an Qc) x :=
    regAt_subtype.mpr ((f.hom.regAt_pt _).comp regAt_subtype_val)
  exact smoothPull_integralCochain _ hf i a

theorem pull_smInt (f : X ⟶ℤ Y) (i : ℤ) (a : QForm Y) :
    (Cell.pull smoothCx (singleZ f)).f i (monoTerm smoothCx i (smInt i a)) =
      monoTerm smoothCx i (smInt i (formPull f a)) := by
  induction f using FreeAbelianGroup.induction_on with
  | of f =>
    rw [formPull_of, ← smInt_map]
    apply monoTerm_ext
    rw [monoTerm_val]
    have h := congrArg (fun p => Cx.Hom.f p i (monoTerm smoothCx i (smInt i a)))
      (cohSingleIso_naturality smoothCx f)
    exact h.trans (congrArg ((smoothCx.map f.op).f i) (monoTerm_val ..))
  | _ => simp [*] <;> assumption

theorem smoothRestrict_formH [Smooth X.π] [DrCmp] (i : ℤ)
    {a : QForm X} (ha : Form.d a = 0) :
    smoothRestrict (formH i a) =
      ((S X).coh smoothCx).cl (monoTerm smoothCx i (smInt i a)) := by
  apply (iso_qiso (cohSingleIso smoothCx X) i).1
  rw [monoTerm, Cx.Hom.H_cl _ ((cycle_smInt i ha).map (cohSingleIso smoothCx X).inv),
    iso_inv_hom_apply]
  exact (sqH (cohSingleIso_nat _ smoothRes X) _).trans (int_formH i ha)

def leadInt (f : S X ⟶ S Y) (i : ℤ) :
    QForm Y →ₗ[ℂ] ((Cell.cone f).coh smoothCx).E i where
  toFun a := lead smoothCx f i (smInt i a)
  map_add' a b := by
    apply lead_ext <;> simp
    · rw [lead_inr, lead_inr, lead_inr]
    · rw [lead_inl, lead_inl, lead_inl, add_zero]
  map_smul' c a := by
    apply lead_ext <;> simp
    · rw [lead_inr, lead_inr]
    · rw [lead_inl, lead_inl, smul_zero]

theorem smoothConj_leadInt (f : S X ⟶ S Y) (i : ℤ) (a : QForm Y) :
    ((Cell.cone f).cohNat smoothConj).f i (leadInt f i a) = leadInt f i a.bar :=
  (lead_nat _ f smoothConj _).trans (congrArg _ (smoothConj_smInt i a))

/-- The singular class is represented by `a` on Y with zero edge term. -/
structure ConeIntegral {f : S X ⟶ S Y} (b : H (Cell.cone f) i) (a : QForm Y) : Prop where
  cycle : ((Cell.cone f).coh smoothCx).Cycle (leadInt f i a)
  eqn : smoothRestrict b = ((Cell.cone f).coh smoothCx).cl (leadInt f i a)

namespace ConeIntegral

variable {f : S X ⟶ S Y} {b c : H (Cell.cone f) i} {x y : QForm Y}

theorem zero : ConeIntegral (i := i) (f := f) 0 0 := by constructor <;> simp

theorem smul (a : ℂ) (h : ConeIntegral b x) : ConeIntegral (a • b) (a • x) where
  cycle := by rw [map_smul]; exact h.cycle.smul a
  eqn := by rw [map_smul, map_smul, h.eqn, cl_smul a h.cycle]

theorem sub (h : ConeIntegral b x) (g : ConeIntegral c y) :
    ConeIntegral (b-c) (x-y) where
  cycle := by rw [map_sub]; exact h.cycle.sub g.cycle
  eqn := by rw [map_sub, map_sub, h.eqn, g.eqn, cl_sub h.cycle g.cycle]

theorem add (h : ConeIntegral b x) (g : ConeIntegral c y) :
    ConeIntegral (b+c) (x+y) := by simpa using h.sub (g.smul (-1))

theorem bar (h : ConeIntegral b x) : ConeIntegral (barH b) x.bar where
  cycle := by rw [← smoothConj_leadInt]; exact h.cycle.map _
  eqn := by rw [smoothRestrict_bar, h.eqn, Cx.Hom.H_cl _ h.cycle, smoothConj_leadInt]

theorem primitive [Smooth X.π] [Smooth Y.π] [DrCmp]
    {g : X ⟶ℤ Y} {w : H (Cell.cone (singleZ g)) j}
    (e : i+1=j) (h : ConeIntegral w (Form.d x)) (dx : Form.d (formPull g x) = 0) :
    w = delta (singleZ g) e (formH i (formPull g x)) := by
  have h' := h.cycle
  change ((Cell.cone (singleZ g)).coh smoothCx).Cycle (lead smoothCx _ _ (smInt _ _)) at h'
  rw [← d_smInt e] at h'
  apply smoothRestrict_injective
  · rintro (_ | _)
    · exact ‹Smooth X.π›
    · exact ‹Smooth Y.π›
  · rw [h.eqn, smoothRestrict_delta, smoothRestrict_formH i dx, ← pull_smInt]
    rw [← primitive_lead smoothCx (singleZ g) e _ h', d_smInt]
    · rfl
    · rw [pull_smInt]
      exact (cycle_smInt i dx).map (cohSingleIso ..).inv

theorem difference [Smooth X.π] [Smooth Y.π] [DrCmp]
    {g : X ⟶ℤ Y} {w : H (Cell.cone (singleZ g)) j}
    (e : i+1=j) (h : ConeIntegral w y) (hx : Form.d x = y - y.bar)
    (dx : Form.d (formPull g x) = 0) :
    w - barH w = delta (singleZ g) e (formH i (formPull g x)) :=
  primitive e (by rw [hx]; exact h.sub h.bar) dx

end ConeIntegral
end OAI.NumberTheory.Transcendence.MixedTate.Zeta

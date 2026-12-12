module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.UFrame
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Rim
import OAI.NumberTheory.Transcendence.Geo.Along.HBC

/-!
# Capture of filtered classes

Compare integral certificates on model charts (over the rim, i.e.,
nonempty-indexed intersections) with filtered logarithmic classes
on the center by equality in filtered logarithmic cohomology of
the rim.

* On a good frame, every filtered class is captured after multiplying
  by a positive integer.
* On any frame, every certificate captures some filtered logarithmic
  class on the center. Moreover that class comes from a sheaf-universal
  integral class on the center model.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open Deep LogFam

attribute [local irreducible]
  TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg



private lemma exists_mult {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℚ N] (f : M →+ N) (h : IsBC (algebraMap ℤ ℚ) f)
    (y : N) : ∃ d : ℕ, 0 < d ∧ ∃ x, f x = d • y := by
  induction y using h.induction with
  | smul q x =>
    refine ⟨q.den, q.den_pos, _, (h.map_smul q.num x).trans ?_⟩
    rw [← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num]
    rfl
  | add y z hy hz =>
    obtain ⟨a,ha,x,hx⟩ := hy
    obtain ⟨b,hb,w,hw⟩ := hz
    exact ⟨a*b, mul_pos ha hb, b • x + a • w, by
      rw [map_add,map_nsmul,map_nsmul,hx,hw,smul_add,←mul_smul,←mul_smul,mul_comm b]⟩

namespace Frame

variable {I : Type} [SmallCategory I] (F : Frame I) {L : ℕ} (p : ℕ)

abbrev LogH (A : Cell I) (i : ℤ) := (A.coh (F.logF p)).H i

abbrev ChartH (L p : ℕ) (A : Cell I) (i : ℤ) := (A.coh (F.chartFil L p)).H i

abbrev ModelH (L p : ℕ) (A : Cell I) (i : ℤ) :=
  (A.coh (F.trayFil L p).Rsections).H i

variable {F}

lemma Room.capture (kit : AffineU.Theorem.{0,0}) (h : F.Room L)
    (A : Cell I) (good : ∀ j, F.Excellent (A.X j)) (i) (y : F.LogH p A i) :
    ∃ d : ℕ, 0 < d ∧ ∃ x, (A.cohNat (h.eval p)).H i x = d • y := by
  let := Cx.ScalarF.int (F.chartFil L p)
  let : Cx.ScalarF ℚ (F.logF p) := evalScalar _ F.lb (LogSch.spScalars ℚ)
  have hc : (A.cohNat (h.eval p)).HBC (algebraMap ℤ ℚ) := by
    refine A.hbc_cohNat _ ?_ fun j => ?_
    · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))
    · exact (@AffineU.Compared.hbcFil _ _ _ _ _ _ _ _ _
        (kit F.generic _ L h.atB _ F.goodBase (F.fit (good j))) p _ _)
  exact exists_mult _ (hc.isBC i) y

variable {J : Type} [SmallCategory J] {ι : Type} [LinearOrder ι] [Fintype ι]

lemma Good.excellent {F : Frame (J × Cube ι)} (g : F.Good) (A : Cell J)
    (j : (rim ι A).ι) : F.Excellent ((rim ι A).X j) :=
  g _ _ j.2.prop

namespace Room

variable {F : Frame (J × Cube ι)} (h : F.Room L) (A : Cell J) {i : ℤ}

include h in
omit [LinearOrder ι] [Fintype ι] in
lemma atCenter : F.center.Room L := h.pre (toCenter J ι)

def Captures (z : F.ChartH L p (rim ι A) i) (x : F.center.LogH p A i) : Prop :=
  ((rim ι A).cohNat (h.eval p)).H i z = (toRim A (F.logF p)).H i x

private lemma lift_mult {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Z) (g : Y →+ Z)
    (hh : ∀ y, ∃ d : ℕ, 0 < d ∧ ∃ z, g z = d • y) (x : X) :
    ∃ d : ℕ, 0 < d ∧ ∃ z, g z = f (d • x) := by simpa using hh (f x)

lemma captures_mult (kit : AffineU.Theorem.{0,0}) (g : F.Good) (x : F.center.LogH p A i) :
    ∃ d : ℕ, 0 < d ∧ ∃ z, h.Captures p A z (d • x) :=
  lift_mult ((toRim A (F.logF p)).H i)
    (((rim ι A).cohNat (h.eval p)).H i)
    (h.capture p kit (rim ι A) (g.excellent A) i) x

private lemma lift_rim {P Q R : (J × Cube ι)ᵒᵖ ⥤ Cx.{0}}
    (a : Cx.NatX P Q) (b : Cx.NatX Q R) (c : Cx.NatX P R)
    (b₀ : Cx.NatX ((toCenter J ι).op ⋙ Q) ((toCenter J ι).op ⋙ R))
    (hb : b.whisker _ = b₀) (e : b.comp a = c)
    (q : (toRim A Q).Qiso) (z) :
    ∃ y, ((rim ι A).cohNat c).H i z =
      (toRim A R).H i ((A.cohNat b₀).H i y) := by
  obtain ⟨y,hy⟩ := (q i).2 (((rim ι A).cohNat a).H i z)
  subst c b₀
  refine ⟨y, ?_⟩
  rw [Cell.cohNat_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, ← hy]
  exact Cx.square_H_apply (toRim_nat A b) y

lemma captures_model [CoverDescent.{0}] (cover : F.Cech)
    (z : F.ChartH L p (rim ι A) i) :
    ∃ y : F.center.ModelH L p A i, h.Captures p A z
      ((A.cohNat (h.atCenter.evalTrayFil p)).H i y) :=
  lift_rim A (F.chartInto L p) (h.evalTrayFil p) (h.eval p) (h.atCenter.evalTrayFil p)
    (evalTrayFil_pre _ h p) (h.eval_into p)
    (toRim_qiso A _ (cover.descent L p A)) z

end Room
end Frame
end OAI.NumberTheory.Transcendence.IntegralSearch

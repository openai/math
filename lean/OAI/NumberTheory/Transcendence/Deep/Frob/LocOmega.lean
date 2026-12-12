module

public import OAI.NumberTheory.Transcendence.Geo.Log.OmegaBC
public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk
public import OAI.NumberTheory.Transcendence.Deep.Frob.LogStalk
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Base change of differentials in localized pushouts
-/

noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff OAI.NumberTheory.Transcendence.Prelog

namespace RingHom

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {f : R →+* S} {g : A →+* B}

section

open TrivSqZeroExt

variable {M : Type*} [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

private def perturb {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) : A →+* TrivSqZeroExt B M where
  toFun x := ⟨g x, δ x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero g) h.zero
  map_one' := TrivSqZeroExt.ext (map_one g) h.one
  map_add' x y := TrivSqZeroExt.ext (map_add g ..) (h.add x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul g ..)
    ((h.mul x y).trans (by erw [snd_mul, op_smul_eq_smul]; rfl))

private lemma perturb_snd {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) (x) :
    (perturb h x).snd = δ x := rfl

private lemma perturb_comp {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) :
    (perturb h).comp i = (inlHom B M).comp (g.comp i) :=
  RingHom.ext fun x => TrivSqZeroExt.ext rfl (h.const ⟨x, rfl⟩)

private lemma extend (square : LocalizedPushout i f g j)
    (δ : A → M) (τ : (triv A).M → M)
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) :
    ∃ ε ν, (Diff.over (triv B) j).IsDeriv (RingHom.id B) ε ν ∧
      (∀ x, ε (g x) = δ x) ∧ (∀ x, ν ((trivHom (triv B) g).map x) = τ x) := by
  let q := (fstHom B B M).toRingHom
  have : IsLocalHom q := ⟨fun _ => isUnit_iff_isUnit_fst.mpr⟩
  obtain ⟨d, hd, hdg, hdj⟩ := square.lift q (perturb h) ((inlHom B M).comp j)
    (by rw [perturb_comp, square.comm, comp_assoc]) (RingHom.id B) rfl rfl
  have fst (x) : (d x).fst = x := DFunLike.congr_fun hd x
  have k : (Diff.over (triv B) j).IsOrd (RingHom.id B) (fun x => (d x).snd) :=
    { add x y := by rw [map_add, snd_add]
      mul x y := by rw [map_mul, snd_mul, op_smul_eq_smul, fst, fst, id_apply, id_apply]
      const := by
        rintro _ ⟨x, rfl⟩
        rw [← comp_apply, hdj]
        rfl
      chain := fun w => w.elim }
  refine ⟨_, _, k.triv, fun x => ?_, fun _ => h.log_one.symm⟩
  rw [← comp_apply, hdg, perturb_snd]

private lemma uniq (square : LocalizedPushout i f g j)
    (u v : (Diff.over (triv B) j).Omega →ₗ[B] M)
    (e : ∀ x, u ((Diff.over (triv B) j).dx (g x)) = v ((Diff.over (triv B) j).dx (g x))) :
    u = v := by
  have t : perturb ((Diff.over (triv B) j).isDeriv.map u) =
      perturb ((Diff.over (triv B) j).isDeriv.map v) := by
    apply square.hom_ext
    · exact RingHom.ext fun x => TrivSqZeroExt.ext rfl (e x)
    · rw [perturb_comp, perturb_comp]
  exact Diff.triv_ext (fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun t x))

end

public lemma LocalizedPushout.omegaBC (h : LocalizedPushout i f g j) :
    (Diff.over (triv A) i).OmegaBC (Diff.over (triv B) j) (trivHom _ g) := by
  refine Diff.OmegaBC.criterion (Diff.allows_over (fun x => ?_)) ?_ ?_
  · rw [← comp_apply, h.comm, comp_apply]
    exact Diff.dx_const _ ⟨_, rfl⟩
  · intro M _ _
    let := Module.compHom M ((RingHom.id B).fromOpposite (fun _ _ => mul_comm ..))
    have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
    exact extend h
  · intro M _ _ u v e _
    let := Module.compHom M ((RingHom.id B).fromOpposite (fun _ _ => mul_comm ..))
    have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
    exact uniq h u v e

public lemma LocalizedPushout.of_localization
    (comm : g.comp i = j.comp f) (M : Submonoid R) (N : Submonoid A)
    (hf : letI := f.toAlgebra; IsLocalization M S)
    (hg : letI := g.toAlgebra; IsLocalization N B) :
    LocalizedPushout i f g j := by
  let := f.toAlgebra
  let := g.toAlgebra
  refine .of_liftLocal comm ?_
  intro T _ q _ a b e h _
  have u (y : N) : IsUnit (a y) := by
    apply IsUnit.of_map q
    rw [← comp_apply, h]
    exact IsLocalization.map_units B y
  have l : (IsLocalization.lift u : B →+* T).comp g = a :=
    IsLocalization.lift_comp u
  refine ⟨_, IsLocalization.ringHom_ext N ?_, l, IsLocalization.ringHom_ext M ?_⟩
  · rw [show algebraMap A B = g from rfl, comp_assoc, l, h, id_comp]
  · rw [show algebraMap R S = f from rfl, comp_assoc, ← comm, ← comp_assoc, l, e]

public lemma LocalizedPushout.of_localization_id (N : Submonoid A)
    (hg : letI := g.toAlgebra; IsLocalization N B) :
    LocalizedPushout i (RingHom.id R) g (g.comp i) :=
  .of_localization rfl ⊥ N (IsLocalization.self bot_le) hg

end RingHom

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

public lemma Diff.OmegaBC.of_pl
    {A : PLRing} {B : PLRing} {C : PLRing} {D : PLRing}
    {i : A.Hom C} {f : A.Hom B} {j : B.Hom D} {g : C.Hom D}
    (e : g.comp i = j.comp f)
    (h : RingHom.LocalizedPushout i.ring f.ring g.ring j.ring)
    (sf : f.log.IsStrict) (sg : g.log.IsStrict) :
    (Diff.rel i.log).OmegaBC (Diff.rel j.log) g.log :=
  .rel h.omegaBC f.log (fun x => congrArg (fun k => k.ring x) e)
    (fun x => congrArg (fun k => k.map x) e) sg sf

namespace LogFam.Map

public lemma IsBC.omegaBC {S T : LogSch} {u : S ⟶ T}
    {X : LogFam S} {Y : LogFam T} {f : X.Map Y u}
    (h : f.IsBC) (x : X.X) :
    (Y.diff.stalk (f.hom.hom x)).OmegaBC (X.diff.stalk x)
      (f.hom.stalkMap x).log :=
  .of_pl (f.w_stalk x) (h.sq.localizedPushout_mapOs x)
    (h.base.stalkMap' ..) (h.strict x)

end LogFam.Map
end OAI.NumberTheory.Transcendence

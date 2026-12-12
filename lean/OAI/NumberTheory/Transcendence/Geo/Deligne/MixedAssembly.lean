module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Integrators

/-!
# Mixed Hodge theory assembly

Use integrators of two kinds:

* The one computing our cohomology (extend; cell).
* The error of extension descent at a good pair. Since unfiltered descent
  holds and we have strictness for this integrator too, we also have
  descent for the filtrations!
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deligne Analytic

variable {K : Type} [Field K]

namespace Deligne

variable {A B : (SNC K)ᵒᵖ ⥤ Cx}

lemma descent_of_strict (a : Cx.NatX A B)
    (h : ∀ Y n, Injective ((Integrator.error Y).hmap a n))
    (hB : (unit B).Qiso) :
    (unit A).Qiso := by
  intro Y
  refine (Integrator.error_acyclic Y.unop).mp fun n => ⟨fun _ _ => h Y.unop n ?_⟩
  exact ((Integrator.error_acyclic Y.unop).mpr (hB Y) n).elim ..

lemma descent_of_qiso {a : Cx.NatX A B} (ha : a.Qiso) (hA : (unit A).Qiso) :
    (unit B).Qiso := by
  intro Y
  apply (ha Y).cancel_right
  rw [← Cx.NatX.comp_app, ← unit_naturality]
  exact (extendMap_qiso ha _).comp (hA Y)

end Deligne

namespace Geo

open DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF DiffSpace.sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  toHol MixedLog.conjugate
  CxSh.god CxSh.sectionCx CxSh.Hom.rg CxSh.Arrow.rg
  snTest
  Deligne.extend extendMap fullUnit unit
  Cell.coh Cell.cohNat

attribute [local semireducible] holExt holFil holUnit holFilUnit holFilInc
attribute [local implicit_reducible] holExt holFil SnPair.openF

variable (s : K →+* ℂ)

namespace MixedAssembly

lemma inj [AnalyticFiltered] [LogPurity] (I : Integrator (SNC K)ᵒᵖ) (p n) :
    Injective (I.hmap ((LogHolOpen s).comp (LogHolinc s p)) n) := by
  rw [I.hmap_comp]
  exact (I.qiso (qiso_LogHolOpen s) n).1.comp ((MixedLog.outcome s I).inj_F p n)

end MixedAssembly

theorem HodgeComparison.assemblyStep [AnalyticFiltered] [LogPurity] :
    HodgeComparison where
  inj X s n p := MixedAssembly.inj s (Integrator.cell X).extended p n
  unitF s p := by
    refine descent_of_strict _ (fun Y => MixedAssembly.inj s (Integrator.error Y) p) ?_
    rw [← restrict_fullUnit]
    exact fun Y => qiso_holUnit s Y.unop.U

namespace MixedAssembly

lemma leray : (basisWeight s ℂ).via.Qiso :=
  snTest_qiso _ (fun _ => ⟨0,fun _ => Cx.single.isGE⟩)

variable [AnalyticFiltered]

lemma betti : (fullUnit (anGod s ℂ)).Qiso := by
  have h : (restrictMap (toHol s)).Qiso := fun Y => qiso_toHol s Y.unop.U
  intro X
  apply (extendMap_qiso h X).cancel_left
  rw [← Cx.NatX.comp_app, fullUnit_naturality]
  exact qiso_holVia s X

lemma via : (weightTest s ℂ).via.Qiso :=
  fun X => (extendMap_qiso (leray s) X).comp (betti s X)

lemma weight [LogPurity] (w) :
    (unit ((basisWeight s ℂ).level w)).Qiso := by
  refine descent_of_strict _ (fun Y => (MixedLog.outcome s (Integrator.error Y)).inj_W w)
    (descent_of_qiso (leray s) ?_)
  rw [← restrict_fullUnit]
  exact fun _ => betti s _

attribute [local irreducible] Cell.betSh Cx.Hom.H

variable (X : Cell (SchFT K)) (n : ℤ)

abbrev I (X : Cell (SchFT K)) : Integrator.{0} (SNC K)ᵒᵖ :=
  (Integrator.cell X).extended

local notation "cast" => X.betSh (SFT.anFunctor (Sp.pt s)) ℂ n

def e :
    X.HB (Sp.pt s) ℂ n ≃+ (I X).H n (restrictBasis (anGod s ℂ)) :=
  (ZigComparison.zigs X (Sp.pt s) ℂ n).equiv.trans
    (AddEquiv.ofBijective _ (X.qiso_cohNat (fun _ => betti s _) n))

omit [AnalyticFiltered] in
private lemma mem_extended_iff {P : (SchFT K)ᵒᵖ ⥤ Cx.{0}}
    (T : FilTest (restrictBasis P)) (w : ℤ) (z : (X.coh P).H n) :
    z ∈ T.extended.onCoh X n w ↔
      ∃ y, (I X).hmap (T.inc w) n y =
        (I X).hmap T.via n ((X.cohNat (fullUnit P)).H n z) := by
  change z ∈ FilTest.through
    ((X.cohNat ((extendMap T.via).comp (fullUnit P))).H n)
    ((I X).hmap (T.inc w) n) ↔ _
  refine FilTest.mem_through.trans ?_
  rw [Cell.cohNat_comp, Cx.Hom.comp_H]
  exact exists_congr fun _ => eq_comm

omit [AnalyticFiltered] in
private lemma trans_ofBijective_apply {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A ≃+ B) (g : B →+ C) (hg : Bijective g) (x : A) :
    (f.trans (AddEquiv.ofBijective g hg)) x = g (f x) := rfl

private lemma e_apply (x : X.HB (Sp.pt s) ℂ n) :
    e s X n x = (X.cohNat (fullUnit (anGod s ℂ))).H n (cast x) :=
  (trans_ofBijective_apply (ZigComparison.zigs X (Sp.pt s) ℂ n).equiv
    ((X.cohNat (fullUnit (anGod s ℂ))).H n)
    (X.qiso_cohNat (fun _ => betti s _) n) x).trans
    (congrArg ((X.cohNat (fullUnit (anGod s ℂ))).H n)
      ((ZigComparison.zigs X (Sp.pt s) ℂ n).equiv_apply x))

lemma W (w x) :
    x ∈ X.W s ℂ n w ↔ ∃ y, (I X).hmap ((basisWeight s ℂ).inc w) n y =
      (I X).hmap (basisWeight s ℂ).via n (e s X n x) := by
  refine (Cell.mem_W_iff X s ℂ n w x).trans
    ((mem_extended_iff X n (P := anGod s ℂ) (basisWeight s ℂ) w (cast x)).trans ?_)
  have h := congrArg ((I X).hmap (basisWeight s ℂ).via n) (e_apply s X n x)
  exact exists_congr fun _ => ⟨fun g => g.trans h.symm, fun g => g.trans h⟩

lemma hol (x) :
    (I X).hmap (restrictMap (toHol s)) n (e s X n x) = X.holBet s n x := by
  rw [X.holBet_eq s n ((ZigComparison.zigs X (Sp.pt s) ℂ n).zig_betSh x),
    holVia, holUnit, ← fullUnit_naturality, Cell.cohNat_comp, Cx.Hom.comp_H]
  rfl

lemma F (p x z) (h : (I X).hmap (LogHolOpen s) n z =
    (I X).hmap (restrictMap (toHol s)) n (e s X n x)) :
    x ∈ X.F s n p ↔ ∃ y, (I X).hmap (LogHolinc s p) n y = z := by
  rw [X.mem_F_holBet, ← hol, ← h]
  have hi : Injective ((I X).hmap (LogHolOpen s) n) :=
    ((I X).qiso (qiso_LogHolOpen s) n).1
  refine exists_congr fun y => ?_
  change (I X).hmap ((LogHolOpen s).comp (LogHolinc s p)) n y = _ ↔ _
  rw [Integrator.hmap_comp, AddMonoidHom.comp_apply, hi.eq_iff]

attribute [local semireducible] MixedLog.conjugate

lemma conj (x) :
    (I X).hmap (restrictMap (MixedLog.conjugate s)) n (e s X n x) = e s X n (X.barB s n x) := by
  have h := ZigComparison.zigs X (Sp.pt s) ℂ n
  refine (X.cohNat_H_square (fullUnit_naturality (MixedLog.conjugate s)) n (cast x)).trans ?_
  refine congrArg _ ((h.betSh_eq _ _).mpr ?_).symm
  rw [MixedLog.conjugate, ← Coeffs.Hom.rg_arrow]
  exact (h.zig_betSh x).post (starRingEnd ℂ).toAddMonoidHom

lemma opposed [LogPurity] : Groups.IsOpposed (X.W s ℂ n) (X.F s n) (X.barF s n) :=
  (MixedLog.outcome s (I X)).identify (e s X n) (X.barB s n)
    (W s X n) (F s X n) (conj s X n) (X.mem_barF s n)

end MixedAssembly

theorem Mixed.assemblyStep [HodgeComparison] [LogPurity] : Mixed where
  opposed X s i := MixedAssembly.opposed s X i
  viaW s := MixedAssembly.via s
  unitW s := MixedAssembly.weight s

end Geo
end OAI.NumberTheory.Transcendence

module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Weight computation on the smooth basis

Consequences of `Geo.Mixed`. The image definition commutes with extension,
including at rational coefficients, by retraction to the complex case. So for
any cell on the smooth basis we can compute W directly on sheaf-theoretic
Betti cohomology on this cell, via the usual décalaged Leray filtration.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deligne Cell

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  extend Cell.coh Cell.cohNat
attribute [local implicit_reducible] SnPair.openF

variable {K : Type} [Field K]

namespace Deligne.FilTest

lemma Maps.pre {J I : Type*} [Category* J] [Category* I]
    {P : J ⥤ Cx} {Q : J ⥤ Cx} {X : FilTest P} {Y : FilTest Q} {f : Cx.NatX P Q}
    (h : X.Maps Y f) (F : I ⥤ J) :
    (X.pre F).Maps (Y.pre F) (f.whisker F) := by
  obtain ⟨u,a,b⟩ := h
  refine ⟨u.whisker F, congrArg (fun g => Cx.NatX.whisker g F) a, fun w => ?_⟩
  obtain ⟨v,e⟩ := b w
  exact ⟨v.whisker F, congrArg (fun g => Cx.NatX.whisker g F) e⟩

variable {P : (SchFT K)ᵒᵖ ⥤ Cx} {Q : (SchFT K)ᵒᵖ ⥤ Cx}
    {X : FilTest (restrictBasis P)} {Y : FilTest (restrictBasis Q)}

def Agrees (X : FilTest (restrictBasis P)) : Prop :=
  ∀ (A : Cell (SNC K)) (i w : ℤ) (x), x ∈ (X.extended.pre (SnPair.openF _).op).onCoh A i w ↔
    x ∈ X.onCoh A i w

lemma agrees_of_units (hv : (Deligne.unit X.target).Qiso)
    (hw : ∀ w, (Deligne.unit (X.level w)).Qiso) : X.Agrees :=
  fun A i w => X.mem_extended_pre_iff A i w
    (A.qiso_cohNat (fun _ => hv _) i).injective
    (A.qiso_cohNat (fun _ => hw w _) i).surjective

lemma Agrees.retract (h : Y.Agrees)
    {f : Cx.NatX P Q} {g : Cx.NatX Q P}
    (hf : X.Maps Y (restrictMap f)) (hg : Y.Maps X (restrictMap g))
    (e : g.comp f = Cx.NatX.id P) : X.Agrees := by
  intro A i w x
  have k : (A.cohNat (restrictMap g)).H i ((A.cohNat (restrictMap f)).H i x) = x := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohNat_comp,
      show (restrictMap g).comp (restrictMap f) = Cx.NatX.id _ from congrArg restrictMap e]
    simp
  exact ⟨fun hx => k ▸ hg.onCoh ((h ..).mp ((hf.extended.pre _).onCoh hx)),
    fun hx => k ▸ (hg.extended.pre _).onCoh ((h ..).mpr (hf.onCoh hx))⟩

lemma Agrees.cell (h : X.Agrees) (A : Cell (SNC K)) (i w : ℤ) (x) :
    x ∈ X.extended.onCoh A.snCell i w ↔
      (A.cohMapIso (SnPair.openF _) P).hom.H i x ∈ X.onCoh A i w :=
  (X.extended.map_mem_iff _ A x).symm.trans (h ..)

section
attribute [local irreducible] extended

lemma Agrees.single (h : X.Agrees) (A : SNC K) (i w : ℤ) (x) :
    x ∈ through ((X.extended.via.app (op A.U)).H i) (((X.extended.inc w).app (op A.U)).H i) ↔
      x ∈ through ((X.via.app (op A)).H i) (((X.inc w).app (op A)).H i) := by
  obtain ⟨x, rfl⟩ := (Cx.iso_qiso (cohSingleIso (restrictBasis P) A) i).surjective x
  exact ((X.extended.pre (SnPair.openF _).op).single_mem_iff A x).symm.trans
    ((h ..).trans (X.single_mem_iff A x))

end

lemma qiso_target_unit (hv : X.via.Qiso) (he : X.extended.via.Qiso) :
    (Deligne.unit X.target).Qiso := by
  have : ((Deligne.unit X.target).comp X.via).Qiso := by
    rw [unit_via]; exact fun _ => he _
  exact fun A => (hv A).cancel_right (this A)

end Deligne.FilTest

namespace Geo

variable [Mixed] (s : K →+* ℂ)

omit [Mixed] in
lemma qiso_basisWeight (R : Type) [AddCommGroup R] : (basisWeight s R).via.Qiso :=
  snTest_qiso _ fun _ => ⟨0, fun _ => Cx.single.isGE⟩

lemma basisWeight_agrees : (basisWeight s ℂ).Agrees :=
  FilTest.agrees_of_units
    (FilTest.qiso_target_unit (qiso_basisWeight s ℂ) (Mixed.viaW s)) (Mixed.unitW s)

lemma basisWeight_agrees_subfield {k : Type} [Field k] (σ : k →+* ℂ) :
    (basisWeight s k).Agrees := by
  let := σ.toAlgebra
  obtain ⟨g,hg⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr σ.injective)
  let u := Coeffs.Hom.const (anSites s) (Cx.single.map 0 σ.toAddMonoidHom)
  let v := Coeffs.Hom.const (anSites s) (Cx.single.map 0 g.toAddMonoidHom)
  refine (basisWeight_agrees s).retract (snTest_maps_hom u) (snTest_maps_hom v) ?_
  have e : g.toAddMonoidHom.comp σ.toAddMonoidHom = .id k :=
    congrArg LinearMap.toAddMonoidHom hg
  unfold u v
  rw [← Coeffs.Hom.rg_comp, ← Coeffs.Hom.const_comp, ← Cx.single.map_comp, e,
    Cx.single.map_id, Coeffs.Hom.const_id, Coeffs.Hom.rg_id]

end Geo

namespace Cell
open Geo

attribute [local irreducible] FilTest.extended snTest

variable [Mixed] (s : K →+* ℂ) {k : Type} [Field k] (σ : k →+* ℂ) (i w : ℤ)
include σ

lemma sn_mem_W (A : Cell (SNC K)) {x : A.snCell.HB (Sp.pt s) k i} {z} (h : Zig x z) :
    x ∈ A.snCell.W s k i w ↔
      (A.cohMapIso (SnPair.openF _) (anGod s k)).hom.H i z ∈
        (basisWeight s k).onCoh A i w :=
  (mem_W_iff_of_zig h).trans ((basisWeight_agrees_subfield s σ).cell A i w z)

lemma sn_single_mem_W_test (B : SNC K)
    {x} {z} (h : Betti.ClassZig (singleB (Sp.pt s) k i B.U x) z) :
    x ∈ (single B.U).W s k i w ↔
      z ∈ FilTest.through (((basisWeight s k).via.app (op B)).H i)
        ((((basisWeight s k).inc w).app (op B)).H i) := by
  obtain ⟨z, rfl⟩ := (Cx.iso_qiso (cohSingleIso (anGod s k) B.U) i).surjective z
  rw [mem_W_iff_of_zig ((zig_single_iff B.U x z).mpr h)]
  exact ((basisWeight s k).extended.single_mem_iff B.U z).trans
    ((basisWeight_agrees_subfield s σ).single B i w _)

end Cell
end OAI.NumberTheory.Transcendence

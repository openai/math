module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Betti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Betti.Transfer
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.MixedTate.DA.Local
import OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar

/-!
# Rational Betti cohomology descends to motives

Verify motivic relations.
-/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm

private lemma covering_of_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] (f : X → Y)
    (p : IsProperMap f) (l : IsLocalHomeomorph f) : IsCoveringMap f :=
  fun y => p.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun _ _ => (p.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph f Set.Subset.rfl (fun x _ => by
        obtain ⟨φ, h, rfl⟩ := l x
        exact ⟨φ, h, rfl⟩)))
    l.isLocalHomeomorphOn y (Set.mem_univ y)

private lemma covering_an {S : Scheme.{0}} (s : S.pt ℂ) {X Y : SFT S}
    (p : X ⟶ Y) [Etale p.hom] [IsProper p.hom] :
    IsCoveringMap (p.an s) :=
  covering_of_proper _ (p.hom.isProperMap_an p.over) (p.hom.isLocalHomeomorph_an p.over)

open Cx

private lemma galExact_tr {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx)
    {X Y : C} (p : Y ⟶ X) {I : Type} [Fintype I] [Nonempty I] (σ : I → (Y ⟶ Y))
    (rat : (P.obj (.op X)).HasRatH)
    (t : P.obj (.op Y) ⟶ₖ P.obj (.op X))
    (tp : t.comp (P.map p.op) = Fintype.card I • Cx.Hom.id _)
    (pt : (P.map p.op).comp t = ∑ i, P.map (σ i).op) :
    Cell.GalExact P p σ := by
  intro i
  constructor
  · intro a b e
    apply (rat (Fintype.card I) Fintype.card_pos.ne' i).1
    dsimp only
    rw [← id_H_nsmul_apply, ← id_H_nsmul_apply]
    change (Fintype.card I • Cx.Hom.id _).H i a = (Fintype.card I • Cx.Hom.id _).H i b
    rw [← tp, Hom.comp_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]
  · intro y
    refine ⟨t.H i y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, pt, Hom.sum_H, AddMonoidHom.finsetSum_apply]

variable {k : Type} [Field k] (s : (Sp k).pt ℂ) (R : Type) [Field R]

private noncomputable abbrev singular : (SmFT k)ᵒᵖ ⥤ Cx :=
  (SmFT.forget k).op ⋙ Betti.via (SFT.anFunctor s) R

private lemma local_singular [CharZero R] [BettiExcision] : IsLocal (singular s R) := by
  have rat (X : SmFT k) : ((singular s R).obj (.op X)).HasRatH :=
    hasRatH_of_module R (Betti.cochain R (X.toSFT.pt s))
  refine ⟨rat, ?_, ?_, ?_, ?_⟩
  · intro X h i
    have : IsEmpty (X.toSFT.pt s) := ⟨fun x => h.false x.val.support⟩
    exact inferInstanceAs (Subsingleton ((Betti.cochain R (X.toSFT.pt s)).H i))
  · intro X Y U V a b i p e h
    exact BettiExcision.excision s R i.base p.base a.base b.base (.inr e) h
  · intro X Y p I _ _ σ g
    have := g.etale
    have := g.fin
    have := g.surj
    have over (i : I) (x) : p.base.an s ((σ i).base.an s x) = p.base.an s x :=
      congrArg (fun f : Y ⟶ X => f.base.an s x) (g.over i)
    have transi (x y) (h : p.base.an s x = p.base.an s y) :
        ∃! i, (σ i).base.an s x = y := by
      obtain ⟨i, e, u⟩ := g.transitive x.val y.val (congrArg Subtype.val h)
      exact ⟨i, Subtype.ext e, fun j h => u j (congrArg Subtype.val h)⟩
    obtain ⟨t, tp, pt⟩ := Betti.Transfer.exists_torsor R (covering_an s p.base)
      p.base.ac_surjective (fun i => (σ i).base.an s) over transi
    exact galExact_tr _ _ _ (rat X) t tp pt
  · intro X
    have : ContractibleSpace ((A1 k).pt s) := (A1.anHomeomorph s).contractibleSpace
    let e := (SFT.prodPtHomeo X.toSFT (A1 k) s).toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
        (ContractibleSpace.hequiv_unit _).some).trans
        (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)
    exact Betti.pull_qiso_equiv (A := R) e

public theorem BettiDescent.assemblyStep [BettiExcision] : BettiDescent where
  inverts := by
    intro k _ s R _ _ i A B f w
    exact (local_singular (Sp.pt s) R).qiso_pull_map w i

end OAI.NumberTheory.Transcendence.DAgm

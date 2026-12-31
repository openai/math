module

public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.AF.RankGenerates.RealizableGen
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural

import OAI.NumberTheory.Langlands.FullSub.ModuleFullSub
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Split
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.Law.Pair
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Realizability via endo-port checking on epi-generators closed under action. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open CategoryTheory.Langlands

noncomputable section

open Law
open scoped Ac

variable {A C W : Ac.{0}} [Tensor A]

private def replete (F : AF W C) : FullSub C where
  mem X := ∃ w, Nonempty (IsoA (F w) X)
  zero := ⟨0, ⟨F.zeroIso⟩⟩

  add := by
    rintro X Y ⟨x,⟨u⟩⟩ ⟨y,⟨v⟩⟩
    exact ⟨bip x y, ⟨(F.bipIso x y).trans (bip.iso u v)⟩⟩

variable [Abel C] (F : AF W C)

private theorem generates (h : EpiGenerates F) : (replete F).incl.Generates where
  subquot := by
    intro X
    obtain ⟨w,p,hp⟩ := h X
    refine ⟨⟨F w,w,⟨IsoA.refl _⟩⟩, ?_⟩
    exact ⟨_, aid _, p, (IsoA.refl _).hom_monic, hp⟩
  present {X} s := by
    obtain ⟨w,p,hp⟩ := h s.obj
    refine ⟨⟨F w,w,⟨IsoA.refl _⟩⟩, X, aid X, (replete F).liftMor (p ≫ₐ s.incl), ?_⟩
    change (aid _).pull (p ≫ₐ s.incl).range = _
    rw [hp.range_seq, Mor.aid_pull]; simp

variable [Measured C] [Abel A] [Measured A] [TensorMeasured A]

public theorem engrave [RankGenerationAPI] [ModelAPI] [PortCriterion]
    (a : ActionA C A) (hs : a.toBiAF.RightScaling)
    (h : EpiGenerates F)
    (hc : ∀ w b, ∃ v, Nonempty (IsoA (F v) (a.obj (F w) b)))
    (hp : ∀ w n (g : Fin n → Mor (F w) (F w)),
      AdmissiblePort A (len C (F w)) (len C (F w))
        (fun q => (len C).rk (Fmt.pair a.toBiAF ⟨_, _, g⟩ q))) :
    a.IsRealizable := by
  refine ((generates F h).rankGenerates.realizable_iff hs).mpr ?_
  let p := replete F
  let b := p.action a (by
    intro X hX u
    obtain ⟨w,⟨i⟩⟩ := hX
    obtain ⟨v,⟨j⟩⟩ := hc w u
    exact ⟨v, ⟨j.trans ((a.right u).iso i)⟩⟩)
  refine (PortCriterion.of_endo b _
    ((len C).respectsSplit.map p.incl) ?_).realizable
  intro X n f
  let x := p.incl X
  obtain ⟨w,⟨i⟩⟩ : ∃ w, Nonempty (IsoA (F w) x) := X.2
  let u : Fmt C (Fin n) := ⟨x, x, fun j => p.incl.map (f j)⟩
  let v : Fmt C (Fin n) :=
    ⟨F w, F w, fun j => i.hom ≫ₐ u.arr j ≫ₐ i.inv⟩
  let e : v.Iso u := ⟨i, i, fun j => by simp [v]⟩
  rw [p.incl.map_aid, Length.rk_aid]
  change AdmissiblePort A (len C x) (len C x) (fun q => (len C).rk (Fmt.pair a.toBiAF u q))
  rw [← (len C).iso i]
  convert hp w n v.arr using 1
  funext q
  rw [← (len C).rk_epic_seq (a.toBiAF.iso e.src (Fmt.Iso.refl q).src).hom_epic,
    ← Fmt.pair_iso, (len C).rk_seq_monic _ (IsoA.hom_monic _)]

end
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

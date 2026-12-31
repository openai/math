module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Needle
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Vertical linkage across test links
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Crewed Space

namespace Eiger
namespace SectionAux

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}

lemma ext {f g : M ⟶ N} (hm : M.IsBundle) (hn : N.IsBundle) (hr : Reduced X)
    (t : (QC.unit X).Sec) (hd : Dense t.zeroSetᶜ)
    (he : ∀ {A} (x : X A), IsUnit (t.eval x : A) → f.appL x = g.appL x) :
    f = g := by
  let graph (a : M ⟶ N) : (QC.homObj ⟨M, hm⟩ N).Sec :=
    { eval := a.appL
      naturality := fun φ h => (M.isBC φ h).ext fun e =>
        ((M.isBC φ h).mapHom_apply (N.mapL φ h) _ _).trans (a.naturality φ h e).symm }
  have eq : graph f = graph g := QC.Sec.ext_open (hn.homObj _) hr t hd @he
  apply QC.hom_ext
  intro A x v
  have h : f.appL x = g.appL x := congrArg (fun s => s.eval x) eq
  exact LinearMap.congr_fun h v

end SectionAux
end Eiger

namespace Farm

variable [ClimateAPI S] [LinkAPI R.toGround]
    {O : Layer S} {M : Farm O} {Q : Link M.job}

lemma Climate.agree_eval (hc : M.Climate) (h : M.Test Q)
    (A : ValEnv R.k) (w : Q.space A.R)
    (hx : M.param.val (Q.src.app w) ≠ 0) (hy : M.param.val (Q.dst.app w) ≠ 0) :
    VDivR.eval A _ hx = VDivR.eval A _ hy := by
  apply LinearMap.ext
  intro d
  have hw : Q.job.param.val w ≠ 0 := hx
  exact (VDivR.eval_pull A hw (GD.fromDiscrete M.gd Q.src) Q.away d).symm.trans
    ((congrArg (VDivR.eval A w hw) (hc.agree h d)).trans
      (VDivR.eval_pull A hw (GD.fromDiscrete M.gd Q.dst) h.toFine.away d))

variable [ChartedAPI R.k]

lemma Climate.carry (hc : M.Climate) (h : M.Test Q)
    (L : VLine M.param) (s : L.Sec) (hs : L.Extends s) :
    ∃ u : (QC.pull Q.src).obj L.line.sheaf.val ≅ (QC.pull Q.dst).obj L.line.sheaf.val,
    (∀ {A} (w : Q.space A), u.hom.app w (s.eval (Q.src.app w)) = s.eval (Q.dst.app w)) ∧
    ∀ (i : M.gd.arr ⟶ Q.space)
      (hi : ∀ {A} (z : M.gd.arr A),
        M.gd.Edge z (Q.src.app (i.app z)) (Q.dst.app (i.app z)))
      {A} (z : M.gd.arr A), u.hom.app (i.app z) = L.line.sheaf.act (hi z) := by
  let a := GD.fromDiscrete M.gd Q.src
  let b := GD.fromDiscrete M.gd Q.dst
  let L₁ : VLine Q.job.param := L.pull a Q.away
  let L₂ : VLine Q.job.param := L.pull b h.toFine.away
  have H : L₁.div = L₂.div :=
    (hc.joint h).agree hc.toClean (VDiv.bare L.div)
  obtain ⟨e, he⟩ := (VLine.div_eq_iff _ _).mp H

  refine ⟨(EQC.forget _).mapIso e, ?_, ?_⟩
  · have h₁ : L₁.Extends (s.pull Q.src) := hs.pull a Q.away
    have h₂ : L₂.Extends (s.pull Q.dst) := hs.pull b h.toFine.away
    have eq := (h₁.map e.hom he).unique h₂
      ⟨h.charted.reduced, h.dense⟩
    exact fun _ w => congrArg (fun s => s.eval w) eq
  · intro i hi
    let m : (QC.pull i).obj L₁.line.sheaf.val ⟶ (QC.pull i).obj L₂.line.sheaf.val :=
      QC.Hom.mk' (fun z => L.line.sheaf.act (hi z))
        (fun φ h v => (L.line.sheaf.map_act φ _ _ _ _ h v).symm)
    suffices E : (QC.pull i).map e.hom.hom = m from
      fun _ z => congrArg (fun g => g.app z) E
    refine Eiger.SectionAux.ext (L₁.line.isLine.isBundle.pull _)
      (L₂.line.isLine.isBundle.pull _) hc.good.reduced_arr _ hc.good.dense_arr ?_
    intro A z hz
    have hx : IsUnit (Q.job.param.val (i.app z)) := by
      change IsUnit (M.param.val (Q.src.app (i.app z)))
      rw [← (hi z).src]
      exact hz

    change e.hom.hom.appL (i.app z) = L.line.sheaf.act (hi z)
    apply LinearMap.ext
    intro v
    erw [← (L₁.frame _ hx).coeff_smul_vec v, map_smul, map_smul]
    exact congrArg _ ((he _ hx).trans
      (L.act (hi z) hx (h.toFine.away _ hx)).symm)

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

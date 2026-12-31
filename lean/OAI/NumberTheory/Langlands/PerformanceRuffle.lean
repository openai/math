module

public import OAI.NumberTheory.Langlands.Gleam
import OAI.NumberTheory.Langlands.DG.GermFamily.HZero

/-! # Wavering isomorphisms with prescribed seed behavior -/

public section
namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory Filter DG
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace DG.Mist

variable (p : Mist) {D : DGCat.{0}} [Stable D] {x y : D.triCat.ac}

lemma of_mix {f g : p.I → Mor x y} (h : p.mix f = p.mix g) :
    ∀ᶠ i in p.l, f i = g i := by
  change (p.s D).q.h.map (p.pack (x := x) (y := y) f) = _ at h
  refine ((p.s D).of_q_h (g := p.pack g) h).mono fun i e => ?_
  erw [peek,peek] at e
  exact e

lemma surf (u : Mor (p.fog D x) (p.fog D y)) : ∃ f, p.mix f = u := by
  obtain ⟨g,e⟩ := (p.s D).q_h_surjective (p.cone x) (p.cone y) u
  refine ⟨fun i => ((p.s D).p i).h.map g, Eq.trans ?_ e⟩
  exact (p.s D).q_h_glue (.of_forall fun i => p.peek _ i)

lemma surf_iso (u : IsoA (p.fog D x) (p.fog D y)) :
    ∃ f : p.I → IsoA x y, p.mix (fun i => (f i).hom) = u.hom := by
  obtain ⟨f,e⟩ := p.surf u.hom
  obtain ⟨g,w⟩ := p.surf u.inv
  have a : ∀ᶠ i in p.l, f i ≫ₐ g i = aid x :=
    p.of_mix (by rw [← mix_comp,e,w,← mix_const,IsoA.hom_inv,AF.map_aid])
  have b : ∀ᶠ i in p.l, g i ≫ₐ f i = aid y :=
    p.of_mix (by rw [← mix_comp,e,w,← mix_const,IsoA.inv_hom,AF.map_aid])
  have c : ∀ᶠ i in p.l, (f i).IsIso := (a.and b).mono fun i h => ⟨g i,h⟩
  let := p.proper
  obtain ⟨_,k⟩ := c.exists
  classical
  exact ⟨fun i => if h : (f i).IsIso then h.iso else k.iso,
    Eq.trans (p.mix_eq (c.mono fun i l => by beta_reduce; rw [dite_eq_left l]; rfl)) e⟩

end DG.Mist
namespace LatticeModifications.Scene.Acoustic

attribute [local irreducible] DGCat.Obj.comp

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  [SealLaw] {B : Ac.{0}} [Tensor B]
  (p : Mist)

lemma ruffle (s : A.Acoustic m)
    (t : Performance (A.sec m).C B)
    (inner : ∀ a, A.Inner m (t.actor a)) (a b : B)
    (u : p.I → ∀ x, IsoA (t.data.obj a ((A.gen m).seat x)) (t.data.obj b ((A.gen m).seat x)))
    (nat : ∀ {x y} (e : A.seed.edge x y), ∀ᶠ j in p.l,
      (t.data.obj a).map ((A.gen m).speak e) ≫ₐ (u j y).hom =
        (u j x).hom ≫ₐ (t.data.obj b).map ((A.gen m).speak e)) :
    ∃ v : p.I → ∀ x, IsoA (t.data.obj a x) (t.data.obj b x),
      (∀ {x y} (f : Mor x y), ∀ᶠ j in p.l,
        (t.data.obj a).map f ≫ₐ (v j y).hom = (v j x).hom ≫ₐ (t.data.obj b).map f) ∧
      (∀ x, ∀ᶠ j in p.l, (v j ((A.gen m).seat x)).hom = (u j x).hom) := by
  let f a := (t.perform.obj a).seq (p.fogOver _)
  have mem a : A.Haze p m (f a).enh :=
    ⟨_,inner a,OverAF.seq_enh (t.perform.obj a) (p.fogOver _)⟩
  obtain ⟨k,-,e⟩ := (s.through p).lift_iso (mem a) (mem b)
    (fun x => p.mixIso (fun j => u j x)) (fun g => p.mixIso_square (nat g))
  choose v w using fun x => p.surf_iso (k.app x)
  refine ⟨fun j x => v x j, ?_,fun x => p.of_mix ((w _).trans (e x))⟩
  intro x y g
  apply p.of_mix
  rw [← Mist.mix_comp, ← Mist.mix_comp,w,w,← Mist.mix_const,← Mist.mix_const]
  exact k.natural g

end LatticeModifications.Scene.Acoustic
end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.LatticeModifications.DriveStudio
public import OAI.NumberTheory.Langlands.LatticeModifications.Festive
import OAI.NumberTheory.Langlands.Gleam
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Ride regularity by mist-swapping -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open DG Calibration
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {k : A.seed.Carriage N} {s : Performance (A.sec m).C N}
    (h : A.Emcee m k s)

include h
lemma Emcee.inner (a) : A.Inner m (s.actor a) := by
  obtain ⟨_,hz⟩ := tube_nonempty L
  have g := h.factor a hz
  rcases g.nonneg.eq_or_lt with e|l
  · rw [← e] at g
    exact .inr (Price.Factor.zero.mp g)
  · exact .inl ⟨_,fun _ t => (h.factor a t).mk_shows l⟩

lemma Emcee.carnival [SealLaw]
    (r : A.Acoustic m) (p : Mist)
    (swap : ∀ a b, len N a = len N b →
      ∃ u : p.I → ∀ x, IsoA ((A.gen m).seat (k.sit x a)) ((A.gen m).seat (k.sit x b)),
        ∀ {x y} (e : A.seed.edge x y), ∀ᶠ j in p.l,
          (A.gen m).speak (k.edge e a) ≫ₐ (u j y).hom =
            (u j x).hom ≫ₐ (A.gen m).speak (k.edge e b)) :
    A.Carnival m k s := by
  refine ⟨⟨p.regular _ ?_,h.lit,h.factor⟩,h.rides,r⟩
  obtain ⟨i,n,-⟩ := h.rides
  change ∀ x a, IsoA (s.data.obj a ((A.gen m).seat x)) ((A.gen m).seat _) at i
  have nat {x y} (e : A.seed.edge x y) (a) :
      (s.data.obj a).map ((A.gen m).speak e) ≫ₐ (i y a).hom =
        (i x a).hom ≫ₐ (A.gen m).speak (k.edge e a) := by
    have g := n e a
    unfold Performance.action at g
    erw [Orch.action_aid] at g
    exact g
  intro a b eq
  obtain ⟨u,w⟩ := swap a b eq
  apply r.like p s h.inner a b fun j x =>
    (i x a).trans ((u j x).trans (i x b).symm)
  intro x y e
  refine (w e).mono fun j t => ?_
  apply (i y b).hom_isIso.cancel_right.mp
  simp only [IsoA.trans_hom,IsoA.symm_hom,Mor.seq_assoc]
  rw [IsoA.inv_hom,Mor.seq_aid,raₐ% nat,nat,raₐ% IsoA.inv_hom,t]

end OAI.NumberTheory.Langlands.LatticeModifications.Scene

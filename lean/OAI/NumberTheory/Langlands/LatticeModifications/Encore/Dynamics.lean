module

public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Coherent
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Pitch
import OAI.NumberTheory.Langlands.Cuts.LayerCut

/-! # Acoustic coherence -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open _root_.CategoryTheory DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section
variable {C A : Ac.{0}}

private lemma af_ext {f g : AF C C} (h : f.obj = g.obj)
    (k : ∀ ⦃x y⦄ (u : Mor x y), f.map u ≍ g.map u) : f = g := by
  cases f
  cases g
  cases h
  congr
  funext _ _ u
  exact eq_of_heq (k u)

variable [Tensor A] {s t : Orch C A}

private lemma orch_ext (h : s.obj = t.obj)
    (a : ∀ ⦃i j⦄ (u : Mor i j) (x), (s.map u).app x ≍ (t.map u).app x)
    (b : ∀ i j x, ((s.assoc i j).app x).hom ≍ ((t.assoc i j).app x).hom)
    (c : ∀ x, (s.unit.app x).hom ≍ (t.unit.app x).hom) :
    s = t := by
  cases s
  cases t
  cases h
  congr
  · funext _ _ u; exact AT.ext fun x => eq_of_heq (a u x)
  · funext i j; exact AI.ext fun x => eq_of_heq (b i j x)
  · exact AI.ext fun x => eq_of_heq (c x)

end

variable {C : DGCat.{0}} [Stable C] {A : Ac.{0}} [Tensor A]
    (e : Performance C A)

private lemma parts : ∃ p : Play.Parts e.actor, p.orch = e.data := by
  choose m hm using fun a b (u : Mor a b) => e.perform.arrow u
  choose z hz using fun a b => OverAF.promoted_iso (e.perform.assoc a b)
  obtain ⟨w,hw⟩ := OverAF.promoted_iso e.perform.unit
  refine ⟨⟨m _ _,z,w⟩,orch_ext (funext fun a => af_ext rfl (fun _ _ u =>
    heq_of_eq ((e.perform.obj a).map_eq u))) ?_ ?_ ?_⟩
  · intro a b u x
    exact heq_of_eq (congrArg (·.app x) (hm a b u))
  · intro a b x
    exact heq_of_eq (congrArg (fun i => (i.app x).hom) (hz a b))
  · intro x
    exact heq_of_eq (congrArg (fun i => (i.app x).hom) hw)

private lemma action_eq (p : Play C A) (h : p.orch = e.data) :
    p.action = e.action := by
  have u : p.orch.Sound := h.symm ▸ e.sound
  rw [← p.orch_action u]
  unfold Performance.action
  simp only [h]

variable {ι : Type} {L : Lab ι} {s : Scene L} {k : Seal.Mode} [SealLaw]
local notation "P" => s.Inner k

public lemma coherent (e : Performance (s.sec k).C A)
    (h : s.Acoustic k) (g : ∀ a, P (e.actor a)) :
    Coherent e := by
  have one : P _ := Lab.Access.id _
  have c := h.ready.clear k
  have au := h.audible c
  constructor
  · obtain ⟨p,hp⟩ := parts e
    have a : p.orch.Sound := hp.symm ▸ e.sound
    let X : _ → (s.sec k).C.triCat.ac := (s.gen k).obj
    let t := p.extend X (fun _ => a _) P g (fun _ _ => (g _).comp (g _)) au.ext
    have e' : t.orch = e.data := hp
    refine ⟨t,t.coherent_of X (fun _ => a _) P one (fun _ f x => f.comp (g x)) au.ext,
      rfl,e',action_eq e t e'⟩
  · have w (v) : P (e.perform.word v).enh := by
      induction v with
      | nil => exact one
      | cons _ _ a => exact a.comp (g _)
    intro v u
    let f := w v
    let k' := w u
    exact Chord.neg_seal (h.ready.spec _) (Scene.entry_echo c f) (Scene.entry_echo c k')
      (Scene.entry_orth f k') (Chord.neg_sketch (G := s.seed) (fun i j => by
        obtain ⟨z,hz,p,a,b⟩ := h.narrow i j
        exact Cuts.noNeg _ (f.high hz a) (k'.low hz b)))

end OAI.NumberTheory.Langlands.LatticeModifications.Encore

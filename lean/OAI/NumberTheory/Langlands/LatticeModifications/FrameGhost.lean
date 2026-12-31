module

public import OAI.NumberTheory.Langlands.LatticeModifications.Transitive
public import OAI.NumberTheory.Langlands.LatticeModifications.Torsor

/-! # Ghost gauge points and frame action -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space LatGlue

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B C : CommAlgCat.{0} k} {l m : ℕ∞}

namespace ghostGauge

variable [PerfectRing A p]

lemma pt_injective : Function.Injective (pt (A := A) (p := p) (n := n) (E := E)) := by
  intro g h e
  let x : Frames p n E ⊤ A := fun _ ↦ LatFr.standard ..
  apply x.gauge_bijective.injective
  apply Frames.pt_bijective.injective
  rw [← frame.ghost_pt, ← frame.ghost_pt, e]

lemma pt_bijective : Function.Bijective (pt (A := A) (p := p) (n := n) (E := E)) := by
  refine ⟨pt_injective, ?_⟩
  intro z
  let a := frame.ghostAc p k n E ⊤
  let x : Frames p n E ⊤ A := fun _ ↦ LatFr.standard ..
  obtain ⟨y,e⟩ := Frames.pt_bijective.surjective (a.act z x.pt)
  obtain ⟨g,rfl⟩ := x.gauge_bijective.surjective y
  have e : a.act (pt g) x.pt = a.act z x.pt := (frame.ghost_pt ..).trans e
  refine ⟨g, LocEq.eq (fun q ↦ ?_)⟩
  obtain ⟨s,hs,h,hh⟩ := (zar_eta.surj z q).exists_away
  obtain ⟨h,rfl⟩ := ((onPerfect p k n E).rawEquiv _).surjective h
  change pt (A := AwayAlg s) h = _ at hh
  apply Near.of_away hs
  intro B f
  rw [Space.map_comp, Space.map_comp, ← hh, ← pt_map]
  replace e := congrArg ((frame p k n E ⊤).map (toAway s)) e
  unfold a at e
  erw [Gr.Ac.natural, Gr.Ac.natural, ← hh, ← pt_map, ← Frames.pt_map,
    frame.ghost_pt, frame.ghost_pt] at e
  exact congrArg (fun g ↦ (ghostGauge p k n E).map f (pt g))
    ((Frames.gauge_bijective _).injective (Frames.pt_bijective.injective e))

end ghostGauge

namespace frame
variable [Finite E]

lemma ghost_bijective (x : frame p k n E ⊤ A) :
    Function.Bijective (fun g ↦ (ghostAc p k n E ⊤).act g x) := by
  let G := ghostGauge p k n E
  let X := frame p k n E ⊤
  let a := ghostAc p k n E ⊤
  let f : (G ×ₛ X) ⟶ X ×ₛ X :=
    { app := fun z ↦ (z.2,a.act z.1 z.2)
      naturality := fun _ _ ↦ Prod.ext rfl (a.natural ..).symm }
  have hf : PerfectEquiv p f := by
    intro B _
    have hv (y : frame p k n E ⊤ B) : Function.Bijective (fun g ↦ a.act g y) := by
      obtain ⟨v,rfl⟩ := Frames.pt_bijective.surjective y
      rw [← Function.Bijective.of_comp_iff _ ghostGauge.pt_bijective]
      convert Frames.pt_bijective.comp v.gauge_bijective using 1
      exact funext fun g ↦ ghost_pt g v
    constructor
    · rintro ⟨g,y⟩ ⟨h,z⟩ e
      change (y,_) = (z,_) at e
      obtain ⟨rfl,e⟩ := Prod.mk.inj e
      exact Prod.ext ((hv y).injective e) rfl
    · rintro ⟨y,z⟩
      obtain ⟨g,e⟩ := (hv y).surjective z
      exact ⟨⟨g,y⟩,Prod.ext rfl e⟩
  have h := (isIso_iff_bijective f).mp hf.isIso A
  constructor
  · intro g g' e
    have e' : f.app (g,x) = f.app (g',x) := Prod.ext rfl e
    exact congrArg Prod.fst (h.injective e')
  · intro y
    obtain ⟨⟨g,z⟩,e⟩ := h.surjective (x,y)
    change (z,_) = (x,y) at e
    obtain ⟨rfl,e2⟩ := Prod.mk.inj e
    exact ⟨g,e2⟩

end frame
end OAI.NumberTheory.Langlands.LatticeModifications

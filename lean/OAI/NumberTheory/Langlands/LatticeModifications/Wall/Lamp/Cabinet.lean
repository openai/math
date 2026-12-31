module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Street

/-!
# # Wealth of moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open Ordnance AG Mint Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type}

namespace Cabinet
variable {E : A.Edition σ} {I : Type} [Preorder I] {T : Node.Tower R.k I}
  {C : Cabinet E T} (h : C.Ready)

variable (C)

lemma moves {i j} {x : C.city.cells i} {y : C.city.cells j}
    {f} (g : f ∈ C.city.moves x y) :
    ∃ (e : i ≤ j) (a : C.Car x y), a.Tracks (C.down e) ∧ a.transplant = f := g

variable {C}
namespace Ready
include h

lemma stay {i} {x y : C.city.cells i} (a : C.Car x y)
    (e : a.layer = .refl _) : a.transplant ∈ C.city.moves x y := by
  refine ⟨le_rfl,a,?_,rfl⟩
  rw [Cell.Arrow.Tracks, h.refl]
  exact Cell.Arrow.Tracks.of_refl e

lemma regular (b : A.Body) (v : E.Valid) : C.city.battalion.Regular where
  sees x := (b.day ((C.z _).val x.2)).sees
  nice := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f g
    obtain ⟨_,a,_,rfl⟩ := C.moves g
    exact ⟨b.ok a,fun w => (v.pull a ((h.ready _).ok x) w).symm⟩
  id := by
    rintro ⟨i,x⟩
    simpa only [Cell.Arrow.transplant_refl] using! h.stay (x := x) (y := x) (.refl _) rfl
  comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ g f hg hf
    obtain ⟨e,a,ha,rfl⟩ := C.moves hf
    obtain ⟨d,s,hs,rfl⟩ := C.moves hg
    refine ⟨e.trans d,a.trans s,?_,a.transplant_trans s⟩
    rw [Cell.Arrow.Tracks, h.trans e d]
    exact ha.trans hs

lemma rich [Finite σ] (b : A.Body) (v : E.Valid) : C.city.battalion.Rich where
  toRegular := h.regular b v
  healthy x := v.healthy b ((h.ready _).ok x.2)
  floor x :=
    let d := b.day ((C.z _).val x.2)
    ⟨d.chart,d.airy,d.tiled,d.flat⟩
  tiny := by
    rintro ⟨i,x⟩ J hj
    obtain ⟨Y,a,e,d,_,pair⟩ := b.tiny ((C.z i).val x) J hj
    obtain ⟨y,rfl⟩ := (h.ready i).has x a
    exact ⟨⟨i,y⟩,a.transplant,h.stay (x := x) (y := y) a e,RealCoeff.of d,pair⟩
  meets := by
    rintro ⟨i,x⟩ d e hd he
    let X := (C.z i).val x
    obtain ⟨Y,_,⟨a,l,rfl⟩,parts⟩ := (b.policy X.holds).split X hd he
    obtain ⟨y,rfl⟩ := (h.ready i).has x a
    exact ⟨⟨i,y⟩,a.transplant,h.stay (x := x) (y := y) a l,parts⟩

variable [ScanAPI R] (b : A.Body)
include b

lemma sooner {i j} (x : C.city.cells i) (e : i ≤ j) :
    ∀ᶠ y in (C.z j).soon, Nonempty (C.city.Move x (b := j) y) := by
  filter_upwards [(C.z j).builds b (h.ready j).reed (C.down e) ((C.z i).val x)]
    with y ⟨a,ha⟩
  exact ⟨C.move e a ha⟩

lemma advance {i j} (x : C.city.cells i) (e : i ≤ j) :
    ∃ (y : C.city.cells j) (m : C.city.Move x y),
      ∀ ⦃w⦄, w ∈ (C.city.q x).M.special.gd.positive →
        EPicR.pull m.ref.map w ∈ (C.city.q y).M.special.gd.positive := by
  obtain ⟨Y,a,ha,pos⟩ := b.advance ((C.z i).val x) (C.down e) (h.ready j).reed
  obtain ⟨y,rfl⟩ := h.has e x a
  exact ⟨y,C.move e a ha,pos⟩

omit h in
lemma moves_eq {i j} {x : C.city.cells i} {y : C.city.cells j}
    {f g} (hf : f ∈ C.city.moves x y) (hg : g ∈ C.city.moves x y) : f = g := by
  obtain ⟨_,a,p,rfl⟩ := C.moves hf
  obtain ⟨_,s,q,rfl⟩ := C.moves hg
  rw [p.unique b q]

lemma ore (v : E.Valid) : C.city.battalion.Ore := by
  let r := h.regular b v
  let := h.directed
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ f g hf hg
  obtain ⟨l,u,y'⟩ := exists_ge_ge j k
  let := (h.ready l).soon b
  obtain ⟨w,⟨s⟩,⟨t⟩⟩ := ((h.sooner b y u).and (h.sooner b z y')).exists
  exact ⟨⟨l,w⟩,s.ref,s.mem,t.ref,t.mem,moves_eq b (r.comp s.mem hf) (r.comp t.mem hg)⟩

lemma flourishes [Finite σ] (v : E.Valid) : C.city.Flourishes where
  rich := h.rich b v
  ore := h.ore b v
  square := by
    rintro i j x y ⟨f,hf⟩
    obtain ⟨e,a,ha,rfl⟩ := C.moves hf
    exact ⟨e,h.along e a ha⟩
  advance {i} x j := by
    let := h.directed
    obtain ⟨k,d,e⟩ := exists_ge_ge i j
    obtain ⟨y,f,_⟩ := h.advance b x d
    exact ⟨k,e,y,⟨f⟩⟩
end Ready
end Cabinet
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

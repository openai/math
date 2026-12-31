module

import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mates
import OAI.NumberTheory.Langlands.PriceCuts

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bureau

/-! # The gap functional: record minus seed

An arbitrary definition on all paints, canonical on backed paints
(when paired with a charge).-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
  (c : Seal.Mode) (F : Face) (m : T.Records) (w : (x.scene U F m).seed.Obj)

def BackedPaint (P : Paint x m) :=
  ∃ (t : Narrow x) (a y : ℚ), 0 ≤ y ∧ t.Backed U F a m b s ∧ (t.duo F a m).hi y = P

def mold (P : Paint x m) : (x.venue U c F m).C.Obj :=
  letI : Nonempty (x.venue U c F m).C.Obj := ⟨((x.scene U F m).gen c).obj w⟩
  Classical.epsilon fun B =>
    ∃ f : B ⟶ _, Carve U b s c F m w P f

variable (x) in
def gap (P : Paint x m) : ((x.venue U c F m).C.Obj → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (mold U b s c F m w P) -
    LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (((x.scene U F m).gen c).obj w)

variable {U b s c F m w} {P : Paint x m}

theorem Carve.backed {B} {f : B ⟶ _} (h : Carve U b s c F m w P f) :
    BackedPaint U b s F m P :=
  let ⟨_,_,_,_,hb,⟨hy,_⟩,eq⟩ := h; ⟨_,_,_,hy,hb,eq⟩


theorem BackedPaint.exists_carve [WhAPI] (p : BackedPaint U b s F m P) (hc : c.up)
    (w : (x.scene U F m).seed.Obj) :
    ∃ (B : (x.venue U c F m).C.Obj) (f : B ⟶ _), Carve U b s c F m w P f := by
  obtain ⟨_,_,_,hy,hb,rfl⟩ := p
  obtain ⟨_,_,h⟩ := WhAPI.exists_record hb hc c w _ hy
  exact ⟨_,_,h.carve hb⟩

theorem Carve.mold {B} {f : B ⟶ _} (h : Carve U b s c F m w P f) :
    ∃ g : Oriel.mold U b s c F m w P ⟶ _, Carve U b s c F m w P g :=
  Classical.epsilon_spec (show ∃ B, ∃ g : B ⟶ _, Carve U b s c F m w P g from ⟨_,_,h⟩)



variable [BureauAPI] {g : (x.venue U c F m).C.Obj → ℂ}
  (hg : IsCharge (C := (x.venue U c F m).C.triCat) g)
include hg

theorem Carve.gap_eq {B} {f : B ⟶ _} (h : Carve U b s c F m w P f) :
    gap x U b s c F m w P g = g B - g (((x.scene U F m).gen c).obj w) := by
  obtain ⟨_,k⟩ := h.mold
  obtain ⟨i,-⟩ := (BureauAPI.bureau x U b s c F m w).same h k (.refl _)
  rw [hg.iso i]
  rfl

variable [WhAPI] (hc : c.up) (w : (x.scene U F m).seed.Obj)
  {Q R : Paint x m}
  (p : BackedPaint U b s F m P) (q : BackedPaint U b s F m Q)
  (r : BackedPaint U b s F m R)

include hc p

theorem gap_top (e : Below (m.station U F) ⊤ P) :
    gap x U b s c F m w P g = 0 := by
  obtain ⟨_,f,h⟩ := p.exists_carve hc w
  have := (BureauAPI.bureau x U b s c F m w).top h e
  rw [h.gap_eq hg,hg.iso (asIso f),sub_self]

include q

theorem gap_twin (e : Twin (m.station U F) P Q) :
    gap x U b s c F m w P g = gap x U b s c F m w Q g := by
  obtain ⟨_,_,h⟩ := p.exists_carve hc w
  obtain ⟨_,_,k⟩ := q.exists_carve hc w
  obtain ⟨i,-⟩ := (BureauAPI.bureau x U b s c F m w).same h k e
  rw [h.gap_eq hg,k.gap_eq hg,hg.iso i]

include r

theorem gap_disjoint (e : Twin (m.station U F) P (Q ⊓ R))
    (d : Below (m.station U F) ⊤ (Q ⊔ R)) :
    gap x U b s c F m w P g =
      gap x U b s c F m w Q g + gap x U b s c F m w R g := by
  obtain ⟨_,_,h⟩ := p.exists_carve hc w
  obtain ⟨_,_,k⟩ := q.exists_carve hc w
  obtain ⟨_,_,l⟩ := r.exists_carve hc w
  obtain ⟨_, -, _, _, i,j⟩ := (BureauAPI.bureau x U b s c F m w).dock h k l e d
  rw [h.gap_eq hg,k.gap_eq hg,l.gap_eq hg,hg j.ext,hg i.ext]
  abel

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

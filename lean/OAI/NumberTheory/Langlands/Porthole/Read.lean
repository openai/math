module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.WireSys.Cone
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Read incidence on an actual porthole
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Porthole

open scoped Ac

variable {N D : Ac.{0}} [Tensor N] [Abel D] [Measured D] {q : AF N D} (p : Porthole q)

def buffer := p.sys.coneForget.seq q

def tray (x : p.sys.cone) : Sb (p.buffer x) := x.2

lemma guard {x y} (f : Mor x y) : (p.buffer.map f).Sends (p.tray x) (p.tray y) := by
  have h : (p.buffer.map f).push (p.tray x) ≤ p.tray y := p.sys.coneForget_inc f
  intro _ a
  exact h ⟨_,a,rfl⟩

def readCut : AF p.sys.cone D where
  obj x := (p.tray x).obj
  map f := (p.guard f).restrict
  map_aid x := (p.tray x).incl_monic.cancel.mp (by simp)
  map_seq {x y z} _ _ := (p.tray z).incl_monic.cancel.mp (by
    rw [Mor.Sends.restrict_incl, Mor.seq_assoc, Mor.Sends.restrict_incl, ← Mor.seq_assoc,
      Mor.Sends.restrict_incl, Mor.seq_assoc, p.buffer.map_seq])
  map_add {x y} _ _ := (p.tray y).incl_monic.cancel.mp (by simp [Mor.add_seq, Mor.seq_add])

def shutter : AT p.readCut p.buffer where
  app x := (p.tray x).incl
  natural f := Mor.Sends.restrict_incl (p.guard f)

lemma shutter_range (x) : (p.shutter.app x).range = p.tray x := (p.tray x).range_incl

lemma shutter_monic (x) : (p.shutter.app x).Monic := (p.tray x).incl_monic

theorem generates_readCut (h : q.SubquotDense) : p.readCut.Generates where
  subquot Y := by
    obtain ⟨X,Z,i,b,hi,hb⟩ := h Y
    let x : p.sys.cone := ⟨X, i.range⟩
    let e := hi.iso (p.shutter_monic x) (p.shutter_range x).symm
    exact ⟨x,Z,e.hom,b,e.hom_monic,hb⟩
  present {x} a := by
    let y : p.sys.cone := ⟨x.1, (p.shutter.app x).push a⟩
    have l : p.tray y ≤ p.tray x :=
      ((p.shutter.app x).push_le_range a).trans (p.shutter_range x).le
    let f : Mor y x := ⟨aid _, (p.sys.map_aid _).le.trans l⟩
    refine ⟨y, x, aid _, f, ?_⟩
    rw [AF.preRange, AF.map_aid, Mor.aid_pull]
    apply (p.shutter_monic x).push_injective
    rw [← Mor.range_seq, p.shutter.natural]
    change (_ ≫ₐ q.map (aid _)).range = _
    erw [q.map_aid, Mor.seq_aid]
    exact p.shutter_range y

end OAI.NumberTheory.Langlands.Porthole

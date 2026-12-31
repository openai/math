module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Matte
public import OAI.NumberTheory.Langlands.AG.GD.FloorAPI
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air

/-! # Matte proofs -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}

namespace Matte

def accent (X : Farm O) (L : Link X.job) : X.AccentLink :=
  ⟨L.space,L.src,L.dst⟩

lemma nice {L} (t : X.Test L) : (accent X L).Nice where
  chart := t.charted
  time := t.t.symm
  projects := t.projects

variable [LiftAPI R.toGround] [RakeAPI R.toGround] [StampAPI] [GD.FloorAPI R.k]

public theorem finish (S : Shape R) : MatteAPI S where
  base c d := {
    toClear := c.clear
    special := c.sp
    closed := c.closed
    range := c.range
    mirrors := fun h => c.mirrors h
    trim := GD.FloorAPI.trim ⟨d.chart,d.airy,d.tiled,d.flat⟩ }
  prepare {O} {X} c _ ctrl := by
    obtain ⟨t,e,f,p⟩ := ctrl.principalize c.toClean (fun _ h => h.toFine)
    refine ⟨_,⟨e.image (accent X), by rintro _ ⟨L,m,rfl⟩; exact nice (f L m)⟩,
      fun s fs h => ?_⟩
    have weed (I) (m : I ∈ s) : Weed X.job I :=
      ⟨(h I m).fg,Set.compl_subset_compl.mpr (h I m).sub⟩
    obtain ⟨Z,r,o⟩ := p fs weed (fun L l I m => (h I m).respects (accent X L) ⟨_,l,rfl⟩)
    refine ⟨Z,r.noble,o,fun I m => ?_⟩
    have w := (weed I m).pull Z
    obtain ⟨D,d,_⟩ := StampAPI.exists_stamp r.noble.charted.blowTest w.fg (r.principal I m)
      (r.noble.dense.mono w.good)
    exact ⟨D,d⟩

public theorem rigFinish (S : Shape R) [AirAPI S] : RigMatteAPI S where
  toMatteAPI := finish S
  climate X := X.nice.climate
  rig {A} X := by
    have := finish S
    obtain ⟨a,ha,p⟩ := MatteAPI.prepare X.nice.climate (X.nice.controls X.loose)
    refine ⟨a,ha,fun s fs h => ?_⟩
    obtain ⟨Z,_,ok,b⟩ := p s fs h
    have ex : ∃ Y, (fleet X.O A.T A.N).Aloft Y ∧
        ∃ g : Y.space ⟶ X.M.space, g ≫ X.M.map = Y.map ∧ ∀ I ∈ s, Shiny g I :=
      ⟨_,ok,Z.map,rfl,b⟩
    obtain ⟨Y,y,g,e,b⟩ := ex
    obtain ⟨M,rfl,m,t⟩ := X.nice.layer.model y
    obtain ⟨equiv,f,rfl,r⟩ := m.toValid.exists_map X.nice.toValid
      (f := .refl X.O) rfl e
    let Y : A.Rig := ⟨X.O,X.r,M,m,t,X.high⟩
    have unit : f.layer.e = 1 := by rw [r]; rfl
    have reads : f.layer.Reads X.r X.r := by rw [r]; exact .refl _
    exact ⟨Y,⟨f,unit,reads,equiv⟩,b⟩

end Matte
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

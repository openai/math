module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan

/-! # Extensionality of layers -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

variable {O P : Layer S} {D : Setting R}

namespace Layer

abbrev recover (O : Layer S) : O.Map O.reed.layer := (Reed.Map.refl O.reed).total 1

namespace Map

set_option backward.isDefEq.respectTransparency.types false in
lemma ext_of_sp [ScanAPI R] {f g : P.Map O}
    (h : O.Valid) (e : f.e = g.e) (u : f.reed = g.reed) : f = g := by
  have hi : IsIso O.recover.map := ScanAPI.recover h
  refine ext e ?_
  ext A x : 2
  apply Space.app_injective O.recover.map
  apply O.reed.wet.injective
  change O.reed.wet (((Reed.Map.refl O.reed).map 1).app (f.map.app x)) =
    O.reed.wet (((Reed.Map.refl O.reed).map 1).app (g.map.app x))
  rw [Reed.Map.map_wet,Reed.Map.map_wet]
  refine Reed.Wet.ext ?_ ?_ ?_
  · simp only [Reed.Map.catchment,f.t,g.t,e]
  · simp only [Reed.Map.catchment,f.base,g.base]
  intro B φ hf _
  refine Subtype.ext ?_
  change O.space.map φ _ = O.space.map φ _
  rw [← f.map.naturality,← g.map.naturality]

  change R.line.map φ ((R.ram 1).app (O.t.app (f.map.app x))) = _ at hf
  rw [R.ram_one,f.t,← (R.ram _).naturality,R.ram_zero_iff,← P.t.naturality] at hf
  exact congrArg (fun m => (m.f.app ⟨_,hf⟩).1) u

lemma ext_of_scan [ScanAPI R] {X : Screen D S} {f g : X.toLayer.Map O}
    (h : O.Valid) (hx : X.Valid) (e : f.e = g.e)
    {p : Scan D O.reed} (hf : f.reed.Reads X.reading.scan p)
    (hg : g.reed.Reads X.reading.scan p) : f = g :=
  ext_of_sp h e (ScanAPI.unique hx (ScanAPI.sp h) hf hg)

lemma Reads.uniq [ScanAPI R] {f g : P.Map O} {r : Reading D P} {s : Reading D O}
    (hf : f.Reads r s) (hg : g.Reads r s)
    (hp : P.Valid) (ho : O.Valid) (e : f.e = g.e) : f = g :=
  ext_of_scan (X:=⟨P,r⟩) ho hp e (p:=s.scan) hf hg

end Map
end Layer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

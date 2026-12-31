module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open CategoryTheory

variable (k : Type) [CommRing k]

/-- Terminal display. -/
def terminal : Display k where
  Obj _ := PUnit
  Arr {S T} _ _ := ULift (S ⟶ T)
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  proj f := f.down
  proj_id _ := rfl
  proj_comp _ _ := rfl

variable {k}

/-- A test. -/
abbrev terminalTest (S : Aff k) : (terminal k).Test := ⟨S, ⟨⟩⟩

/-- An arrow of tests. -/
def terminalArrow {S T : Aff k} (f : S ⟶ T) : terminalTest S ⟶ terminalTest T := ⟨f⟩

variable {X Y : (terminal k).Test}

theorem terminal_ext {f g : X ⟶ Y} (h : baseMap f = baseMap g) : f = g := ULift.ext _ _ h

theorem terminal_cartesian (f : X ⟶ Y) : Cartesian f := fun _ _ p e =>
  ⟨terminalArrow p, ⟨terminal_ext e.symm, rfl⟩, fun _ hp => terminal_ext hp.2⟩

instance : IsPrest (terminal k) where
  cartesian := terminal_cartesian
  hasLift _ _ p := ⟨⟨⟩, terminalArrow p, terminal_cartesian _, rfl⟩

/-- Map to the terminal display. -/
def Display.toTerminal (D : Display k) : DisplayMap D (terminal k) where
  data _ := ⟨⟩
  map' f := terminalArrow (baseMap f)
  map_id' _ := terminal_ext (baseMap_id _)
  map_comp' _ _ := terminal_ext (baseMap_comp _ _)
  base_map' _ := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Geo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw

/-!
# Mesh scenes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

variable {K : Sky} {S : Static} {ι : Type}

/-- Scene of a slot with a finite family of mask panes. Used with a partition. -/
@[instance_reducible]
def maskScene (F : Surface K S) (X : Shape K) (Y : ι → Shape K)
    (m : ∀ i, (Y i).Mask X) : Scene S ι where
  toScreen := F.slot X
  pane i := F.slot (Y i)
  res i := F.res (m i)
  wt i := (Y i).mass / X.mass

/-- Scene split according to pixel addresses. -/
abbrev Geo.scene (g : Geo) (X : Shape g.K) : Scene g.S g.Addr :=
  maskScene g.F X (g.C.cell X) (g.C.partition X).mask

/-- Mesh scene based at the reduction of a surface flag. -/
abbrev Geo.stage (g : Geo) {A : Alphabet} (y : g.F.board.Flag A) (X : Shape g.K) :
    Stage g.S g.Addr A :=
  ⟨g.scene X, (g.F.reduce X).flag y⟩

theorem maskScene_sound [Fintype ι] {F : Surface K S} (h : F.SlotLaw)
    {X : Shape K} {Y : ι → Shape K} (p : X.Partition Y) :
    (maskScene F X Y p.mask).Sound :=
  h.split p

theorem Geo.scene_sound (g : Geo) (h : g.F.SlotLaw) (X : Shape g.K) :
    (g.scene X).Sound :=
  maskScene_sound h (g.C.partition X)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

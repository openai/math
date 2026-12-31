module

public import OAI.NumberTheory.Langlands.VolPeak
public import OAI.NumberTheory.Langlands.AG.Joined

/-! # Direction and peak equivariance -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
open AG _root_.CategoryTheory
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
    {I : Type} (w : WP.Weights I) {f : X ⟶ Y}

section raw

variable {E : I → QC X} {F : I → QC Y} (e : ∀ i, (QC.pull f).obj (F i) ≅ E i)

def reindex : DirSpace E ⟶ DirSpace F :=
  Space.wide.map _ _ f (fun i => Grass.reindex 1 (e i)) (fun _ => rfl)

lemma reindex_π : reindex e ≫ π F = π E ≫ f := rfl

lemma reindex_proj (i) :
    reindex e ≫ proj F i = proj E i ≫ Grass.reindex 1 (e i) := rfl

lemma reindex_pb : IsPullback (reindex e) (π E) (π F) f :=
  Space.wide.map_isPullback (fun i => Grass.reindex_pb _ (e i))

def reindexIso (i) :
    (QC.pull (reindex e)).obj (flares F i) ≅ flares E i :=
  (QC.pull (proj E i)).mapIso (Grass.reindexIso 1 (e i))

abbrev peakArrow := WP.Arrow.reindex (reindexIso e)

variable [Fintype I]

abbrev peakReindex : peak w E ⟶ peak w F := (peakArrow e).map w


lemma peakReindex_proj :
    peakReindex w e ≫ peakProj w F = peakProj w E ≫ f := rfl

lemma peakReindex_pb : IsPullback (peakReindex w e) (peakProj w E) (peakProj w F) f :=
  (WP.Arrow.reindex_pb w (reindexIso e)).paste_vert (reindex_pb e)

abbrev peakIso := (peakArrow e).lineIso w

end raw

open WP (family)

variable (E : I → EQC G)

def action : G.Action (π (family E)) :=
  GD.Action.bunch (fun i => (E i).grassAction 1)

lemma projEq (i) :
    (action E).Equivariant ((E i).grassAction 1) (GD.refl G) (proj _ i) :=
  GD.Action.bunch_proj ..

def eO1 (i : I) : ELine (action E).gd :=
  let L := (E i).O1.pull (projEq E i).map
  { sheaf := { L.sheaf with val := flares (family E) i }
    isLine := L.isLine }

lemma eO1_val (i) : (eO1 E i).val = O1 (family E) i := rfl

abbrev sparks (i) := (eO1 E i).sheaf

variable {E} {F : I → EQC H} {u : GD.Map G H f}
    (e : ∀ i, (EQC.pull u).obj (F i) ≅ E i)

def below (i) : (QC.pull f).obj (family F i) ≅ family E i :=
  EQC.under (e i)

lemma eMotion :
    (action E).Equivariant (action F) u (reindex (below e)) := by
  apply GD.Action.bunch_map
  intro i
  exact ⟨fun _ => rfl, fun a y h =>
    ((EQC.gMotion 1 (e i)).act (a:=⟨(a,y),h⟩) ⟨rfl,rfl⟩).symm⟩


def sparkIso (i) :
    (EQC.pull (eMotion e).map).obj (sparks F i) ≅ sparks E i :=
  EQC.forceIso (reindexIso (below e) i) ⟨(EQC.pull (projEq E i).map).mapIso
    (EQC.gIso 1 (e i)),rfl⟩

lemma sparkIso_hom (i) :
    (sparkIso e i).hom.hom = (reindexIso (below e) i).hom := rfl

variable [Fintype I] (E)

abbrev topAct := WP.action w (sparks E)

def peakAction : G.Action (peakProj w (family E)) :=
  (action E).join (topAct w E)

lemma stage :
    (peakAction w E).Equivariant (action E) (GD.refl G) (WP.π w _) :=
  GD.Action.join_proj ..

def peakLine : ELine (peakAction w E).gd :=
  WP.joinedLine w (sparks E)

lemma peakLine_val :
    (peakLine w E).val = WP.line w (flares (family E)) := rfl

variable {E}

lemma topMotion :
    (topAct w E).Equivariant (topAct w F) (eMotion e).map
      (peakReindex w (below e)) :=
  WP.eEquivariant w (sparkIso e)

lemma peakMotion :
    (peakAction w E).Equivariant (peakAction w F) u (peakReindex w (below e)) :=
  (eMotion e).join (topMotion w e)

def peakLineIso :
    ((peakLine w F).pull (peakMotion w e).map).sheaf ≅ (peakLine w E).sheaf :=
  WP.joinedIso w (eMotion e) (sparkIso e)

lemma peakLineIso_hom :
    (peakLineIso w e).hom.hom = (peakIso w (below e)).hom := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.DirSpace

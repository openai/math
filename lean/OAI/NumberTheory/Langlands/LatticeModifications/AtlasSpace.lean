module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chain
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.FrameSpace

/-! # Chains from standard lattices with or without frame at end -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {w : List (Step n E)} {l l' : ℕ∞}
    {X : Space k} {A B : CommAlgCat.{0} k}

variable (p k w) in
/-- Chains starting at standard lattices. Space B. -/
def based : Space k where
  obj A := {c : chain p k w A // c.src = latSpace.std p n E A}
  map φ c := ⟨(chain ..).map φ c.val, by rw [chain.map_src, c.property, latSpace.map_std]⟩
  map_id _ := Subtype.ext ((chain ..).map_id _)
  map_comp _ _ _ := Subtype.ext ((chain ..).map_comp ..)

namespace based

variable (p k w) in
@[simps]
def inc : based p k w ⟶ chain p k w where
  app := Subtype.val
  naturality _ _ := rfl

@[simp]
lemma map_val (φ : A ⟶ B) (x : based p k w A) :
    ((based ..).map φ x).val = (chain ..).map φ x.val := rfl

@[reassoc (attr := simp)]
lemma inc_src : inc p k w ≫ chain.src .. = toPt _ ≫ latSpace.stdHom .. :=
  Space.hom_ext fun _ x => x.property

lemma hom_ext {f g : X ⟶ based p k w} (h : f ≫ inc .. = g ≫ inc ..) : f = g :=

  Space.hom_ext fun _ x => Subtype.ext <| congrArg (·.app x) h

instance : Mono (inc p k w) := ⟨fun _ _ => hom_ext⟩

variable (a : X ⟶ chain p k w) (h : a ≫ chain.src .. = toPt _ ≫ latSpace.stdHom ..)

include h in
def lift : X ⟶ based p k w where
  app x := ⟨a.app x, congrArg (·.app x) h⟩
  naturality _ _ := Subtype.ext <| a.naturality ..

@[reassoc (attr := simp)]
lemma lift_inc : lift a h ≫ inc .. = a := rfl

variable (p k w) in
lemma isPullback : IsPullback (inc p k w) (toPt _) (chain.src ..) (latSpace.stdHom ..) :=
  .mk' inc_src (fun _ _ _ h _ => hom_ext h) fun _ a _ h => ⟨lift a h, rfl, rfl⟩

end based

variable (p w l A) in
/-- Coordinates on atlas. -/
@[ext (iff := false)]
structure atlas.Point where
  c : chain p k w A
  fr : frame p k n E l A
  src : c.src = latSpace.std p n E A
  tgt : c.tgt = (frame.proj ..).app fr

variable (p k w l) in
/-- Atlas A_l of framed chains. -/
def atlas : Space k where
  obj := atlas.Point p w l
  map φ x :=
    { c := (chain ..).map φ x.c
      fr := (frame ..).map φ x.fr
      src := by rw [chain.map_src, x.src, latSpace.map_std]
      tgt := by rw [chain.map_tgt, x.tgt, Hom.naturality] }
  map_id _ := atlas.Point.ext ((chain ..).map_id _) ((frame ..).map_id _)
  map_comp _ _ _ := atlas.Point.ext ((chain ..).map_comp ..) ((frame ..).map_comp ..)

namespace atlas

lemma ext {x y : atlas p k w l A} (hc : x.c = y.c) (hf : x.fr = y.fr) : x = y :=
  Point.ext hc hf

@[simp] lemma map_c (φ : A ⟶ B) (x : atlas p k w l A) :
    ((atlas ..).map φ x).c = (chain ..).map φ x.c := rfl

@[simp] lemma map_fr (φ : A ⟶ B) (x : atlas p k w l A) :
    ((atlas ..).map φ x).fr = (frame ..).map φ x.fr := rfl

variable (p k w l) in
@[simps]
def path : atlas p k w l ⟶ chain p k w where
  app := Point.c
  naturality _ _ := rfl

variable (p k w l) in
@[simps]
def fr : atlas p k w l ⟶ frame p k n E l where
  app := Point.fr
  naturality _ _ := rfl

@[reassoc (attr := simp)]
lemma path_src : path p k w l ≫ chain.src .. = toPt _ ≫ latSpace.stdHom .. :=
  Space.hom_ext fun _ x => x.src

@[reassoc (attr := simp)]
lemma path_tgt : path p k w l ≫ chain.tgt .. = fr .. ≫ frame.proj .. :=
  Space.hom_ext fun _ x => x.tgt

lemma hom_ext {f g : X ⟶ atlas p k w l}
    (hc : f ≫ path .. = g ≫ path ..) (hf : f ≫ fr .. = g ≫ fr ..) : f = g :=
  Space.hom_ext fun _ x => ext (congrArg (·.app x) hc) (congrArg (·.app x) hf)

variable (p k w l) in
def forget : atlas p k w l ⟶ based p k w := based.lift _ path_src

@[reassoc (attr := simp)] lemma forget_inc : forget p k w l ≫ based.inc .. = path .. := rfl

variable (a : X ⟶ chain p k w) (b : X ⟶ frame p k n E l)
  (hs : a ≫ chain.src .. = toPt _ ≫ latSpace.stdHom ..)
  (ht : a ≫ chain.tgt .. = b ≫ frame.proj ..)

include hs ht in
def lift : X ⟶ atlas p k w l where
  app x := ⟨a.app x, b.app x, congrArg (·.app x) hs, congrArg (·.app x) ht⟩
  naturality _ _ := ext (a.naturality ..) (b.naturality ..)

@[reassoc (attr := simp)] lemma lift_path : lift a b hs ht ≫ path .. = a := rfl
@[reassoc (attr := simp)] lemma lift_fr : lift a b hs ht ≫ fr .. = b := rfl

variable (p k w l) in
lemma isPullback : IsPullback (forget p k w l) (fr ..)
    (based.inc .. ≫ chain.tgt ..) (frame.proj ..) :=
  .mk' path_tgt (fun _ _ _ h => hom_ext <| congrArg (· ≫ based.inc ..) h)
    fun _ a b h => ⟨lift (a ≫ based.inc ..) b (by simp; rfl) h, rfl, rfl⟩

variable (p k w) in
/-- Lower endpoint frame precision. -/
def lower (h : l ≤ l') : atlas p k w l' ⟶ atlas p k w l :=
  lift (path ..) (fr .. ≫ frame.lower _ _ _ _ h) path_src (by simp)

@[reassoc (attr := simp)] lemma lower_path (h : l ≤ l') :
    lower p k w h ≫ path .. = path .. := rfl

@[reassoc (attr := simp)] lemma lower_fr (h : l ≤ l') :
    lower p k w h ≫ fr .. = fr .. ≫ frame.lower _ _ _ _ h := rfl

@[reassoc (attr := simp)] lemma lower_forget (h : l ≤ l') :
    lower p k w h ≫ forget .. = forget .. := rfl

@[simp] lemma lower_c (h : l ≤ l') (x : atlas p k w l' A) :
    ((lower p k w h).app x).c = x.c := rfl

@[simp] lemma lower_fr_app (h : l ≤ l') (x : atlas p k w l' A) :
    ((lower p k w h).app x).fr = (frame.lower _ _ _ _ h).app x.fr := rfl

@[simp] lemma lower_refl : lower p k w (le_refl l) = 𝟙 _ :=
  hom_ext rfl (by simp)

@[reassoc (attr := simp)]
lemma lower_lower {m : ℕ∞} (h : l' ≤ m) (g : l ≤ l') :
    lower p k w h ≫ lower p k w g = lower p k w (g.trans h) :=
  hom_ext rfl (by simp)

variable (p k w) in
lemma lower_isPullback (h : l ≤ l') :
    IsPullback (lower p k w h) (fr ..) (fr ..) (frame.lower _ _ _ _ h) :=
  .of_right (by rw [lower_forget, frame.lower_proj]; exact isPullback ..) (lower_fr h) (isPullback ..)

end atlas

variable (p w l) in
/-- Framed chain, in the raw sense. -/
@[ext (iff := false)]
structure Atlas (R : Type) [CommRing R] [ZeroCast R p] [PerfectRing R p] where
  c : Chain p w R
  fr : Frames p n E l R
  src : c.src = Lats.std p n E R
  tgt : c.tgt = fr.lat

namespace Atlas

variable {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]

def lower (h : l ≤ l') (x : Atlas p w l' R) : Atlas p w l R :=
  ⟨x.c, x.fr.lower h, x.src, x.tgt⟩

variable [PerfectRing A p]

def pt (x : Atlas p w l A) : atlas p k w l A :=
  ⟨x.c.pt, x.fr.pt, by rw [Chain.pt_src, x.src, Lats.pt_std],
    by rw [Chain.pt_tgt, x.tgt, frame.proj_pt]⟩

@[simp] lemma pt_c (x : Atlas p w l A) : x.pt.c = x.c.pt := rfl

@[simp] lemma pt_fr (x : Atlas p w l A) : x.pt.fr = x.fr.pt := rfl

@[simp] lemma lower_pt (h : l ≤ l') (x : Atlas p w l' A) :
    (atlas.lower p k w h).app x.pt = (x.lower h).pt :=
  atlas.ext rfl (frame.lower_pt h x.fr)

end OAI.NumberTheory.Langlands.LatticeModifications.Atlas

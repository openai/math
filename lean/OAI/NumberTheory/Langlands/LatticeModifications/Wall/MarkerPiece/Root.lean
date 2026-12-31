module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerPiece.Frame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}

namespace MarkerPiece
variable (p : MarkerPiece Y D)

def forget : p.space ⟶ frames Y :=
  p.locus.ι ≫ (frames Y).coreProj R.p

def forgetGD : p.gd.Map (action Y).gd p.forget :=
  (GD.restrictMap _ p.locus.ι).trans ((action Y).gd.coreProj R.p)

def root (x : p.space A) : RootPt Y A := p.forget.app x

lemma root_map (x : p.space A) (φ : A ⟶ B) :
    p.root (p.space.map φ x) = (p.root x).map φ :=
  p.forget.naturality φ x

lemma map_app (x : p.space A) : p.map.app x = (p.root x).pt := rfl

def actor (a : p.gd.arr A) : S.Actor ⊤ A :=
  (p.forgetGD.arr.app a).actor

lemma fits (a : p.gd.arr A) : (p.actor a).Fits 0 :=
  (p.forgetGD.arr.app a).fits

lemma root_act {x y : p.space A} {a : p.gd.arr A} (h : p.gd.Edge a x y) :
    (p.root x).act _ (p.fits a) = p.root y := by
  have h' := h.push p.forgetGD
  have : (p.forgetGD.arr.app a).src = p.root x := h'.src
  rw [← this]
  exact h'.tgt

lemma actor_map (a : p.gd.arr A) (φ : A ⟶ B) :
    p.actor (p.gd.arr.map φ a) = Actor.map φ (p.actor a) :=
  congrArg (fun a => a.actor) (p.forgetGD.arr.naturality φ a)

lemma actor_mapGD (a : p.gd.arr A) :
    (p.mapGD.arr.app a).actor = Actor.lower le_top (p.actor a) :=
  rfl

variable [PerfectRing A R.p]

private lemma triangle (x : p.space A) :
    (frames Y).map (inv (core.proj R.p A)) (p.root x) = x.val := by
  change (frames Y).map _ ((frames Y).map (core.proj R.p A) _) = _
  erw [← (frames Y).map_comp, IsIso.hom_inv_id, map_id]
  rfl

lemma injective_root : Function.Injective (p.root (A := A)) := by
  intro x y e
  apply Subtype.ext
  rw [← p.triangle, ← p.triangle, e]

lemma mem (x : p.space A) : p.Mem (p.root x) :=
  Mem.map x.property (core.proj R.p A)

def of (x : RootPt Y A) (h : p.Mem x) : p.space A :=
  ⟨_, h.map (inv (core.proj R.p A))⟩

lemma root_of (x : RootPt Y A) (h : p.Mem x) : p.root (p.of x h) = x := by
  change (frames Y).map _ ((frames Y).map _ x) = _
  erw [← (frames Y).map_comp, IsIso.inv_hom_id, map_id]

lemma exists_edge {x y : p.space A} {c : S.Actor ⊤ A} (h : c.Fits 0)
    (e : (p.root x).act c h = p.root y) :
    ∃ a : p.gd.arr A, p.gd.Edge a x y ∧ p.actor a = c := by
  let b : (action Y).gd.arr A := ⟨p.root x, c, h⟩
  have hb : (action Y).gd.Edge b (p.root x) (p.root y) := ⟨rfl, e⟩
  have hc := hb.map (inv (core.proj R.p A))
  rw [p.triangle, p.triangle] at hc
  let a : p.gd.arr A :=
    ⟨x, y, (action Y).gd.arr.map (inv (core.proj R.p A)) b, hc.src, hc.tgt⟩
  refine ⟨a, ⟨rfl, rfl⟩, ?_⟩
  have v : p.forgetGD.arr.app a = b := by
    change (action Y).gd.arr.map _ ((action Y).gd.arr.map _ b) = _
    rw [← (action Y).gd.arr.map_comp, IsIso.inv_hom_id, map_id]
  rw [actor, v]

set_option backward.isDefEq.respectTransparency.types false in
lemma arrow_ext {a b : p.gd.arr A} (hs : p.gd.src.app a = p.gd.src.app b)
    (ha : p.actor a = p.actor b) : a = b := by
  have e : p.forgetGD.arr.app a = p.forgetGD.arr.app b := by
    apply Reframe.Arrow.ext _ ha
    exact (p.forgetGD.src a).trans ((congrArg p.forget.app hs).trans (p.forgetGD.src b).symm)
  have f : p.root (p.gd.tgt.app a) = p.root (p.gd.tgt.app b) := by
    rw [root, root, ← p.forgetGD.tgt, ← p.forgetGD.tgt, e]
  apply GD.Restrict.Arrow.ext hs (p.injective_root f)
  change (action Y).gd.arr.map (core.proj R.p A) a.val =
    (action Y).gd.arr.map (core.proj R.p A) b.val at e
  have := congrArg ((action Y).gd.arr.map (inv (core.proj R.p A))) e
  rwa [← (action Y).gd.arr.map_comp, ← (action Y).gd.arr.map_comp,
    IsIso.hom_inv_id, map_id, map_id] at this

end MarkerPiece
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Beat
import OAI.NumberTheory.Langlands.Cuts.LayerCut

/-!
# Commuting square criterion with an extra actor variable
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord
set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG Lab

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {D : DGCat.{0}}
variable [Stable D] [SealLaw]
variable (r : A.Ready) (tiny : A.Tiny m)

section

-- Pointwise version
variable {p : Prices ι D} (c : L.Clear m p)
    {F H : Enh (A.sec m).C D} (f : A.Entry m p F) (h : A.Entry m p H)

include tiny f h in
omit [SealLaw] in
private lemma negObs (i j) :
    D.NoNeg (F.ob ((A.gen m).obj i)) (H.ob ((A.gen m).obj j)) := by
  obtain ⟨z, hz, k⟩ := tiny Bool (fun b => if b then i else j) (show (0:ℝ) < 1/2 by norm_num)
  exact (p z).noNeg (f.high hz (k true).1) ((p z).low_mono (h.low hz (k false).2) (by norm_num))

include r tiny c f h

lemma double_entry : Double (logbook A m D) F H :=
  double_logbook r (Scene.entry_echo c f) (Scene.entry_echo c h)
    (Scene.entry_orth f h) (negObs tiny f h)

lemma neg_entry : ((A.sec m).C ⇉ D).NoNeg F H :=
  neg_seal (r.spec m) (Scene.entry_echo c f) (Scene.entry_echo c h) (Scene.entry_orth f h)
    (neg_sketch (G := A.seed) (negObs tiny f h))

end

/-- Inspect a family (say indexed by actors) of enhanced functors, by
restriction to generators. -/
abbrev desk (A : Scene L) (m) (D : DGCat.{0}) (G : Graph) :
    Diag G.shape ((A.sec m).C ⇉ D) ⥤ G.Rep (A.seed.Rep D.Obj) :=
  G.sketch _ ⋙ Graph.Rep.postF (logbook A m D)

variable {G : Graph}

section
variable {p : Prices ι D} (c : L.Clear m p)
    {x y : Diag G.shape ((A.sec m).C ⇉ D)}
    (u : ∀ i, A.Entry m p (x.ob i)) (v : ∀ i, A.Entry m p (y.ob i))
include r tiny c u v

lemma double_desk : Double (desk A m D G) x y :=
  (double_sketch fun i j => neg_entry r tiny c (u i) (v j)).comp
    (Double.post (fun i j => double_entry r tiny c (u i) (v j)))

lemma neg_desk : (G.shape ⤇ ((A.sec m).C ⇉ D)).NoNeg x y :=
  neg_sketch (fun i j => neg_entry r tiny c (u i) (v j))

end

/-- Audit a chord in such families. -/
abbrev audit (A : Scene L) (m) (D : DGCat.{0}) (G : Graph) :
    Diag shape (G.shape ⤇ ((A.sec m).C ⇉ D)) ⥤ Ray (G.Rep (A.seed.Rep D.Obj)) :=
  hear _ ⋙ Ray.mapping (desk A m D G)

open Graph Rep

private abbrev onSide (A : Scene L) (m) (D : DGCat.{0}) (G : Graph) :=
  twist shape G.shape ((A.sec m).C ⇉ D) ⋙ G.sketch _ ⋙ postF (listen A m D) ⋙ Ray.outer G

section
omit [SealLaw] [Stable D]

private lemma hear_natural {C : Type*} [Category* C] (F : D.Obj ⥤ C) (G : Graph) :
    hearGraph G D ⋙ Ray.mapping (postF F) =
      postF (hear D ⋙ Ray.mapping F) ⋙ Ray.outer G := rfl

private lemma right_side :
    onSide A m D G =
      (Scout.graph G).west ((A.sec m).C ⇉ D) ⋙ Ray.mapping (postF <| logbook A m D) := by
  rw [onSide, listen, ← hear_natural, Scout.west,
    Functor.assoc, Functor.assoc]
  rfl

private lemma sideIso : Nonempty (audit A m D G ≅ onSide A m D G) := by
  obtain ⟨i⟩ := (Scout.graph G).swapIso ((A.sec m).C ⇉ D)
  rw [right_side]
  exact ⟨Functor.isoWhiskerRight i (Ray.mapping (postF <| logbook A m D))⟩

end

section
omit [SealLaw]
variable {C E E' : Type*} [Category* C] [Category* E] [Category* E']

private def OpenAt (F : C ⥤ E) (x y : C) : Prop :=
  Function.Surjective (F.map : (x ⟶ y) → _)

variable {x y : C} {F F' : C ⥤ E}

private lemma OpenAt.comp (h : OpenAt F x y) {G : E ⥤ E'}
    (k : OpenAt G (F.obj x) (F.obj y)) : OpenAt (F ⋙ G) x y :=
  show Function.Surjective (G.map ∘ F.map) from Function.Surjective.comp k h

private lemma OpenAt.of_iso (h : OpenAt F x y) (i : F ≅ F') : OpenAt F' x y := by
  intro g
  obtain ⟨f, hf⟩ := h (i.hom.app x ≫ g ≫ i.inv.app y)
  refine ⟨f, (cancel_epi (i.hom.app x)).mp ?_⟩
  rw [← i.hom.naturality, hf]
  simp

private lemma Double.openAt (h : Double F x y) : OpenAt F x y := h.2

end

variable {q : I → Prices ι D} (b : Beat L m q)

omit [SealLaw] in
private lemma twistEntry
    (x : Diag shape (G.shape ⤇ ((A.sec m).C ⇉ D)))
    (u : ∀ t i, A.Entry m (q t) ((x.ob t).ob i)) (i t) :
    A.Entry m (q t) ((((twist _ _ _).obj x).ob i).ob t) := by
  have k := u t i
  rw [← twist_row x t] at k
  exact k

include r tiny b

private lemma auditOpen
    (x y : Diag shape (G.shape ⤇ ((A.sec m).C ⇉ D)))
    (u : ∀ t i, A.Entry m (q t) ((x.ob t).ob i))
    (v : ∀ t i, A.Entry m (q t) ((y.ob t).ob i)) :
    OpenAt (audit A m D G) x y := by
  obtain ⟨i⟩ := sideIso (A := A) (m := m) (D := D) (G := G)
  refine OpenAt.of_iso ?_ i.symm
  unfold onSide
  refine OpenAt.comp (Double.openAt (twist_double x y)) ?_
  refine OpenAt.comp ?_ (Double.openAt (Double.comp (Double.post ?_) (Ray.double_outer ..)))
  · exact (G.sketch _).map_surjective
  · intro i j
    exact double_listen r tiny b (twistEntry x u i) (twistEntry y v j)

/-- A commuting map of inspected rays lifts to a commuting map of rays,
provided a common beat is followed. -/
lemma double_ray_desk
    {x y : Ray (Diag G.shape ((A.sec m).C ⇉ D))}
    (u : ∀ t i, A.Entry m (q t) ((x.obj t).ob i))
    (v : ∀ t i, A.Entry m (q t) ((y.obj t).ob i)) :
    Double (Ray.mapping (desk A m D G)) x y := by
  constructor
  · intro f g h
    exact Ray.Arrow.ext fun t =>
      (double_desk r tiny (b.clear t) (u t) (v t)).1 (congrArg (fun a => a.app t) h)
  · rw [← hear_diagram x, ← hear_diagram y]
    intro f
    obtain ⟨g, h⟩ := auditOpen r tiny b x.diagram y.diagram u v f
    exact ⟨(hear _).map g, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord

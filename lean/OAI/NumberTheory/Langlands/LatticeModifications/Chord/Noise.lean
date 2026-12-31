module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Mesh
public import OAI.NumberTheory.Langlands.DG.Discrete
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Kernel
import OAI.NumberTheory.Langlands.DG.Quasi

/-!
# Short-segment discrete mapping spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

variable {D : DGCat}

def hear (D : DGCat) : Diag shape D ⥤ Ray D.Obj where
  obj := read
  map f := ⟨atV f, fun _ => atV_naturality f _⟩
  map_id _ := Ray.Arrow.ext fun _ => atV_id ..
  map_comp _ _ := Ray.Arrow.ext fun _ => atV_comp ..

lemma hear_diagram (x : Ray D.Obj) : (hear D).obj x.diagram = x := by
  change read x.diagram = _
  unfold read
  change Ray.mk x.obj _ _ = Ray.mk x.obj x.seg x.half
  exact Ray.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq (funext x.step_diagram)⟩

/-- Negative Homs vanish at vertices and across any short enough segment. -/
structure Hush (X Y : I → D.Obj) : Prop where
  vertex (t) : D.NoNeg (X t) (Y t)
  near : ∃ d : Mesh, ∀ s, d.near s → D.NoNeg (X s.l) (Y s.r)

namespace Hush
variable {x y : Diag shape D}

lemma double (h : Hush x.ob y.ob) : Double (hear D) x y := by
  obtain ⟨d, h⟩ := h.near
  have gap n (hn : n < 0) : Kernel.Gap d x y n := fun s hs => h s hs _ hn
  constructor
  · intro f g k
    exact Kernel.faithful d (gap _ (by decide)) (gap _ (by decide)) fun t =>
      congrArg (fun u => u.app t) k
  · intro u
    obtain ⟨f, hf⟩ := Kernel.full d (gap _ (by decide)) u.app (fun s _ => u.nat s)
    exact ⟨f, Ray.Arrow.ext hf⟩

open Kernel in
lemma noNeg (h : Hush x.ob y.ob) : (shape ⤇ D).NoNeg x y := by
  obtain ⟨d, k⟩ := h.near
  have gap n (hn : n < 0) : Gap d x y n := fun s hs => k s hs _ hn
  rintro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  apply (Ch.subsingleton_iff ..).mpr
  intro a ha da
  change (C x y).d a = 0 at da
  have v i : ∃ b, Deg n b ∧ (D.hom _ _).d b = V i a :=
    primitive (h.vertex i _ hm) ((V i).deg ha)
      (by rw [Chain.d, da, map_zero]) (by omega)
  choose b hb w using v
  obtain ⟨c, hc, e, -⟩ := make b (fun _ => 0) (fun _ => 0) hb
    (fun _ => Deg.zero ..) (fun _ => Deg.zero ..)
  obtain ⟨r, hr, -, l⟩ := solve_gap d (a := a - (C x y).d c) (ha.sub hc.d)
    (fun i => by rw [map_sub, ← Chain.d, e, w, sub_self])
    (by rw [map_sub, da, Ch.dd, sub_self]) (gap _ (by omega)) (gap _ (by omega))
  rw [add_sub_cancel_right]
  exact ⟨r+c, hr.add hc, by change (C x y).d _ = _; rw [map_add, l, sub_add_cancel]⟩

end Hush

variable {G : Graph}

@[instance_reducible]
def hearGraph (G : Graph) (D : DGCat) : G.Rep (Diag shape D) ⥤ Ray (G.Rep D.Obj) :=
  Graph.Rep.postF (hear D) ⋙ Ray.outer G

lemma hearGraph_double {A B : G.Rep (Diag shape D)}
    (h : ∀ a b, Hush (A.obj a).ob (B.obj b).ob) :
    Double (hearGraph G D) A B :=
  Double.comp (Double.post (fun a b => (h a b).double)) (Ray.double_outer ..)

/-- Realize a ray of representations, without changing the vertices. -/
lemma hearGraph_lift (x : Ray (G.Rep D.Obj))
    (h : ∀ a b, Hush (fun t => (x.obj t).obj a) (fun t => (x.obj t).obj b)) :
    ∃ A : G.Rep (Diag shape D),
      (∀ a t, (A.obj a).ob t = (x.obj t).obj a) ∧ ((hearGraph G D).obj A).Tracks x := by
  let y := (Ray.inner G).obj x
  let X a := (y.obj a).diagram
  have h' a b : Hush (X a).ob (X b).ob := h a b
  obtain ⟨A, e, ⟨i⟩⟩ := rep_lift (hear D) y X (fun a b => (h' a b).double)
    (fun a => eqToIso (hear_diagram (y.obj a)))
  exact ⟨A, fun a t => by rw [e]; rfl, Ray.tracks_iff.mpr ⟨(Ray.outer G).mapIso i⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord

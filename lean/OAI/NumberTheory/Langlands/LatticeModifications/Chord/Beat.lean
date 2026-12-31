module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.Access
public import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.Cuts.LayerCut
import OAI.NumberTheory.Langlands.DG.SeqPointwise

/-!
# Enhancements along a price track: uniqueness

Point-pair full faithfulness on ray readings at the generators.
As in calibration:line, use negative vanishing for short pieces; the allowed
length can depend on the generator pair or particular cut.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open CategoryTheory DG Lab

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {D : DGCat.{0}}

variable [Stable D]

/-- An array of prices whose cuts stay close on sufficiently short segments.
Exploiting continuity in the interval coordinate does not require any
uniformity in `z`. -/
structure Beat (L : Lab ι) (m : Seal.Mode) (q : I → Prices ι D) : Prop where
  clear (t) : L.Clear m (q t)
  close {z} : z ∈ L.tube →
    ∃ d : Mesh, ∀ s, d.near s → (q s.r z).Disp (q s.l z) (1/2)

variable {q : I → Prices ι D}

namespace Beat

variable (b : Beat L m q)
include b

lemma hush {z} (hz : z ∈ L.tube)
    {x y : I → D.Obj} {a c : ℝ}
    (high : ∀ t, (q t z).High a (x t)) (low : ∀ t, (q t z).Low c (y t))
    (hc : c ≤ a + 1/2) : Hush x y := by
  obtain ⟨d, h⟩ := b.close hz
  exact {
    vertex t := (q t z).noNeg (high t) ((q t z).low_mono (low t) (by linarith))
    near := ⟨d, fun s hs =>
      (q s.l z).noNeg (high s.l)
        ((q s.l z).low_mono ((h s hs).low (low _)) (by linarith))⟩
  }

lemma orth {z} (hz : z ∈ L.tube)
    {x y : Diag shape D} {c : ℝ}
    (high : ∀ t, (q t z).High c (x.ob t)) (low : ∀ t, (q t z).Low c (y.ob t))
    (f : x ⟶ y) : f = 0 := by
  have h : Hush x.ob y.ob := b.hush hz high low (by linarith)
  refine h.double.1 (Ray.Arrow.ext fun t => ?_)
  exact ((q t z).orth (high t) (low t) (atV f t)).trans (atV_zero (X := x) (Y := y) t).symm

end Beat

/-- Seed images along a ray squeezed like the original seeds. -/
def Keeps (A : Scene L) (m : Seal.Mode) (q : I → Prices ι D) (i : A.seed.Obj) (x : I → D.Obj) : Prop :=
  ∀ t {z}, z ∈ L.tube →
    ∀ {a c}, ((A.sec m).P.price z).Ioc a c ((A.gen m).obj i) →
      (q t z).Ioc a c (x t)

lemma Beat.keeps (b : Beat L m q) (tiny : A.Tiny m)
    {i j : A.seed.Obj} {x y} (u : Keeps A m q i x) (v : Keeps A m q j y) :
    Hush x y := by
  obtain ⟨z, hz, f⟩ := tiny Bool (fun b => if b then i else j) (show (0:ℝ) < 1/4 by norm_num)
  exact b.hush hz (fun t => (u t hz (f true)).1)
    (fun t => (v t hz (f false)).2) (by norm_num)

abbrev frame {C : DGCat.{0}} (t : I) (F : Enh C (shape ⤇ D)) : Enh C D :=
  ((vert D (K := shape) t).post C.bar).obj F

def Pace (A : Scene L) (m) (q : I → Prices ι D) (F : Enh (A.sec m).C (shape ⤇ D)) : Prop :=
  ∀ t, A.Entry m (q t) (frame t F)

namespace Pace
variable {F H : Enh (A.sec m).C (shape ⤇ D)}

lemma keeps (f : Pace A m q F) (i) :
    Keeps A m q i (F.ob ((A.gen m).obj i)).ob :=
  fun t _ hz _ _ a => ⟨(f t).high hz a.1, (f t).low hz a.2⟩

lemma echo (b : Beat L m q) (f : Pace A m q F) : (A.seal m).Echo m F := by
  have h t := Scene.entry_echo (b.clear t) (f t)
  constructor
  · intro up i x u v
    refine seq.isNull_pointwise (fun t => ?_)
    rw [Strict.post_comp]
    exact (h t).up up i x u v
  · intro down i x u v
    refine twr.isNull_pointwise (fun t => ?_)
    rw [Strict.post_comp]
    exact (h t).down down i x u v

lemma orth (b : Beat L m q) (f : Pace A m q F) (h : Pace A m q H) :
    (A.seal m).Orth F H := by
  intro i p X Y high low
  refine b.orth i.2 (c := p) (fun t => (f t).high i.2 ?_) (fun t => (h t).low i.2 ?_)
  · rw [A.price_eq m i.2]; exact high
  · rw [A.price_eq m i.2]; exact low

lemma double [SealLaw] (r : A.Ready) (tiny : A.Tiny m) (b : Beat L m q)
    (f : Pace A m q F) (h : Pace A m q H) :
    Double (scorebook A m D) F H := by
  have hush i j := b.keeps tiny (f.keeps i) (h.keeps j)
  refine Double.comp (double_logbook r (echo b f) (echo b h) (orth b f h) ?_) ?_
  · exact fun i j => (hush i j).noNeg
  · exact hearGraph_double hush

end Pace

lemma pace_twist (x : Diag shape ((A.sec m).C ⇉ D)) :
    Pace A m q ((twist _ _ _).obj x) ↔ ∀ t, A.Entry m (q t) (x.ob t) := by
  simp only [Pace, frame, twist_row]

/-- A transformation of chords is exactly a compatible family on generators,
if the enhancements transport prices at a common beat. -/
lemma double_listen [SealLaw] (r : A.Ready) (tiny : A.Tiny m) (b : Beat L m q)
    {x y : Diag shape ((A.sec m).C ⇉ D)}
    (u : ∀ t, A.Entry m (q t) (x.ob t)) (v : ∀ t, A.Entry m (q t) (y.ob t)) :
    Double (listen A m D) x y :=
  ((twist_double x y).comp (Pace.double r tiny b
    ((pace_twist x).mpr u) ((pace_twist y).mpr v))).of_iso listenIso.some.symm

/-- If two such rays match on generators up to isomorphism, they match. -/
lemma Beat.tracks [SealLaw] (b : Beat L m q) (r : A.Ready) (tiny : A.Tiny m)
    (x y : Ray (Enh (A.sec m).C D))
    (u : ∀ t, A.Entry m (q t) (x.obj t)) (v : ∀ t, A.Entry m (q t) (y.obj t))
    (h : (x.map (logbook A m D)).Tracks (y.map (logbook A m D))) :
    x.Tracks y := by
  have w : ((listen A m D).obj x.diagram).Tracks ((listen A m D).obj y.diagram) := by
    rw [listen, Functor.comp_obj, Functor.comp_obj, hear_diagram, hear_diagram]
    exact h
  obtain ⟨i⟩ := Ray.tracks_iff.mp w
  obtain ⟨j, -⟩ := Double.liftIso
    (double_listen r tiny b (x := x.diagram) u u)
    (double_listen r tiny b (y := y.diagram) u v)
    (double_listen r tiny b v u) (double_listen r tiny b v v) i
  rw [← hear_diagram x, ← hear_diagram y]
  exact Ray.tracks_iff.mpr ⟨(hear _).mapIso j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord

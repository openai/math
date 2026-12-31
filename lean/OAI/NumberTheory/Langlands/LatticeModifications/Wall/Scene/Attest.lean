module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.BeatLat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.ConcertBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.RetagEdge

/-!
# Actual witnesses of meromorphic tunes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}


namespace MerTune

def Attests (u : C.MerTune F.osc) (x : C.Strings) : Prop :=
  ∀ i, (x i).map (C.toMer F.osc i) = (u i).string

variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune F.osc} {v : C'.MerTune F.osc}
  {x : C.Strings} {y : C'.Strings}

lemma Attests.unique {z} (hx : u.Attests x) (hz : u.Attests z) : x = z :=
  funext fun i => Tags.String.map_toMer_injective _ _ ((hx i).trans (hz i).symm)

lemma Attests.lat (h : u.Attests x) (i j) :
    Coset.mk F.osc.WB ((u i).latFrame j) = Coset.toMer ((x i).lat j) :=
  congrArg (fun t => t.lat j) (h i).symm

lemma Attests.aux (h : u.Attests x) (i j) :
    Coset.mk F.osc.WB ((u i).auxFrame j) = Coset.toMer ((x i).aux j) :=
  congrArg (fun t => t.aux j) (h i).symm

lemma Attests.close (h : u.Attests x) (i) :
    Coset.mk F.osc.WB (u.close i) = Coset.toMer ((x i).lat (Fin.last _)) :=
  (u i).mk_close.trans (h.lat i _)

lemma Touch.attests [MatchAPI] (h : u.Touch v) (hx : u.Attests x) :
    ∃ y, v.Attests y := by
  apply MatchAPI.site
  intro i
  obtain ⟨_,_,e⟩ := h i
  obtain ⟨_,h,-⟩ := Coset.beat_match (hx.close i) e
  exact ⟨_,h.symm⟩


lemma Concert.crossNear {e} (h : u.Concert v d e) (hx : u.Attests x) (hy : v.Attests y) :
    CrossNear (d - Depths.const e) x y :=
  ⟨fun i j => Coset.beat_close (hx.lat i j) (hy.lat i j) (h.lat i j),
    fun i j => Coset.beat_close (hx.aux i j) (hy.aux i j) (h.post i (.inr j))⟩

include w in
lemma Concert.voltage {e} (h : u.Concert v d e) (hu : u.Soft r) (hx : u.Attests x) :
    u.voltage = v.voltage := by
  funext ⟨i,j⟩
  exact Step.voltage_beat ((renders hx ⟨i,j⟩).sound ((x i).modifies j))
    (hu.tail i j) hu.nonneg (w.tag i j)
    (by linarith [w.room6 i ((S.profile i).outIdx j),w.p_sq,w.le_p,w.p_nonneg])
    ((mul_le_mul_of_nonneg_right (w.size i j) w.nonneg).trans_lt (w.room ..))
    (h.tail i j)

end MerTune

lemma Tune.attests (x : C.Tune F.osc) : x.mer.Attests x.toFramed.strings :=
  fun _ => (Tags.Framed.map_string _ _).symm

lemma Path.attests {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (x : C.Path A) (z) : (x.evalTune z).Attests (x.strings z) :=
  x.match_strings z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

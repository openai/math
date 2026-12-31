module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Follows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score.ScoreActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MerActor

/-!
# Actors of compatible frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

lemma Shape.Folio.reads (x : S.Folio Q) : x.mer.Reads x.score :=
  ⟨rfl,fun i => ⟨(x i).close,rfl,rfl⟩⟩

lemma Shape.Score.reads_tune (x : S.Score Q.ball) :
    x.tune.mer.Reads (x.map (unitBall Q.B).subtype) := by
  constructor
  · rw [Tune.data_mer,data_tune,data_map,← Matrices.map_comp]
    congr 2
    exact RingHom.ext WB.witt_of
  · intro i
    refine ⟨Gauge.map Witt.Bounded.of (x.close i),?_,?_⟩
    · rw [close_map]; ext; exact Witt.Bounded.toLaurent_of _
    · rw [Tune.close_mer,close_tune]; ext; exact (MF.of_of _).symm

namespace Scene.MerTune.Reads

variable {u v : (residual S F).MerTune Q} {x y : S.Score Q.B}

lemma folio (h : u.Reads x) : ∃ a : S.Folio Q, a.score = x ∧ a.mer = u := by
  choose g hg hu using h.close
  obtain ⟨a,ha,hd,hg'⟩ := Folio.score_lift x u.data h.data g hg
  exact ⟨a,ha,MerTune.ext hd (funext fun i =>
    (congrArg (Gauge.map MF.ofBounded) (hg' i)).trans (hu i))⟩

lemma transfer (hx : u.Reads x) (hy : v.Reads y)
    {a : S.Changes (WittVector R.p Q.B)} (h : x.Transfer y a) :
    ∃ b, u.Transfer v b ∧ Changes.map WB.witt b = a := by
  obtain ⟨x,rfl,rfl⟩ := hx.folio
  obtain ⟨y,rfl,rfl⟩ := hy.folio
  have hs (i) : (x i).string = (y i).string := by
    apply Folio.page_injective S Q i
    rw [← Tags.Framed.map_string,← Tags.Framed.map_string]
    exact h.string i
  obtain ⟨b,hb⟩ := Shape.Transfer.of_string WB.toBounded_injective hs
  exact ⟨b,hb.map (Folio.script S Q) (g := .id _) (fun _ => rfl),
    (h.unique (hb.map (Folio.page S Q) (g := WB.witt) (fun _ => rfl))).symm⟩

end Scene.MerTune.Reads
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

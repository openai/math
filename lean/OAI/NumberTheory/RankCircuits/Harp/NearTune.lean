/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Heading
public import OAI.NumberTheory.RankCircuits.Harp.Tempo
public import OAI.NumberTheory.RankCircuits.Harp.Distant
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Carry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp
open EC ScaleSeq Stencil MatTrop
open Igneous.Freeze (swing shine)

variable {g : Scale} {r : Row} {t q : ℝˢ} {E : Env}
  {v : Cols} {x : Vec} {m : Move} {A : HGL Col ℝ}

open Classical in
@[internal] def mend (p : IPred Tile) (v : Cols) : Cols := ★(fun b => if p b then v b else 0)

open Classical in
theorem mend_heading (p : IPred Tile) (b) :
    heading E r t (mend p v) q b = if b ∈ p then heading E r t v q b else 0 := by
  standardize
  by_cases h : p b <;> simp [h]

theorem mend_spans (c : Zone g) {p : IPred Tile} (f : Fine E g q)
    (h : ∀ b, b ∈ p → g.Mod (hvnorm (heading E r t v q b))) :
    Spans E g r t (mend p v) q :=
  ⟨f,fun b => (heading_mod c b).mp (by rw [mend_heading]; split; apply h; assumption; trop)⟩

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

theorem rowQuery_mend {p : IPred Tile} (low : badRatio p ≺ₐ[expJ 10000] 1)
    (t : Priced T) :
    z.rowQuery r v T q = z.rowQuery r (mend p v) T q := by
  unfold rowQuery peep
  congr 1
  funext i
  unfold chirp
  split; swap; · rfl
  unfold ping
  refine congrArg (fun a => _ • Loss.owe a 0) ?_
  refine z.sound_fray (t.vivid _) (t.vivid _) ⟨p,low,?_⟩
  intro b hb a ea
  standardize with hb ea; subst b
  simp only [Pi.smul_apply,Rack.pluck, Function.comp_apply,Rack.recall,Rack.insertCord,ite_eq_left hb]

namespace Recital

variable {z} (a : z.Recital g r t X) {v' : Cols} {q' : ℝˢ} {T' : Pick z.E}
include a

theorem responsive (s : MostlySpans z.E g r t v q) (p : Priced T) :
    Loss.Responsive g z.sounds (z.rowQuery r v T q) X := by
  obtain ⟨_,l,b⟩ := s.mod
  rw [z.rowQuery_mend l p]
  exact a.response (mend_spans a.zone s.fine b) p

variable [z.PitchEngine]

theorem same_query (s : Spans z.E g r t v q) (s' : Spans z.E g r t v' q')
    (p : Priced T) (p' : Priced T')
    (e : ∀ b, g.Tiny (hvnorm (heading z.E r t v q b - heading z.E r t v' q' b))) :
    (z.rowQuery r v T q X).val =ₐ[g.v] (z.rowQuery r v' T' q' X).val := by
  refine (a.costs_query s p).eq (a.costs_query s' p') fun b i j => ?_
  have d := (aim_tiny a.zone _ _ b).mpr (e b)
  rw [aim_heading,aim_heading] at d
  have m := s.mod b
  generalize profile z.E r t v q b = w, profile z.E r t v' q' b = w' at *
  have b (i) := entry_le_hvnorm (w-w') i
  simp only [Arr.sub_apply] at b
  xtrop only [m,d,b i,b j,entry_le_hvnorm w i,entry_le_hvnorm w j]

theorem same_heading (s : MostlySpans z.E g r t v q) (s' : MostlySpans z.E g r t v' q')
    (p : Priced T) (p' : Priced T')
    (e : MostTiles fun b =>
      g.Tiny (hvnorm (heading z.E r t v q b - heading z.E r t v' q' b))) :
    (z.rowQuery r v T q X).val =ₐ[g.v] (z.rowQuery r v' T' q' X).val := by
  obtain ⟨_,l,h⟩ := (s.mod.and s'.mod).and e
  rw [z.rowQuery_mend l p, z.rowQuery_mend l p']
  refine a.same_query
    (mend_spans a.zone s.fine (fun b m => (h b m).1.1))
    (mend_spans a.zone s'.fine (fun b m => (h b m).1.2))
    p p' fun b => ?_
  rw [mend_heading,mend_heading]
  split
  · exact (h b (by assumption)).2
  · rw [sub_self]; trop

theorem points_eq (s : Points z.E g r t v q x) (s' : Points z.E g r t v' q' x)
    (p : Priced T) (p' : Priced T') :
    (z.rowQuery r v T q X).val =ₐ[g.v] (z.rowQuery r v' T' q' X).val := by
  refine a.same_heading s.mostly s'.mostly p p' ((s.most.and s'.most).mono fun b _ => ?_)
  rw [← sub_sub_sub_cancel_right _ _ x]
  trop

end Recital

end Archive
end OAI.NumberTheory.RankCircuits

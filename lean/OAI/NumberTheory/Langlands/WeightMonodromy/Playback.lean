module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Army
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest.Desk
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
import OAI.NumberTheory.Langlands.ViewsBridge
import OAI.NumberTheory.Langlands.RankLimit.ScoreWeakRep

import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Deposit

/-!
# Playback

Piece readings develop as marker assemblies, and therefore grade.
First we note the supply of limiting flags represented by a sequence of
signals; tightness is inherited from the view and its evaluation of books.
-/

public noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Views

open _root_.Filter

variable {I : Type} {U : UFrame I} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
variable {X S : GradeSeq.{0,0} U} {G : I → Type} {H : I → ℝ}
variable {P : Panel.Session U Ω} {M : ∀ i, Signals (Ω i) (X.sys i)}
variable {L : LensSeq X S G H} {w : I → PosReal} (V : Views P M L w)

include V in
theorem limit_of_mark [Panel.Session.API] [Panel.BookAPI]
    {z} (hz : P.Mild z) {x : (X.win w).Rows}
    (hm : ∀ i t, (M i).mark (z i) t (w i) ((x i).ge t)) :
    ∃ f, (X.win w).Rep x f := by
  let y : P.cuts.Rows := fun i => (P.P i).book (P.X i) (z i)
  have hy : P.cuts.Rep y (P.book z) := P.spec.rep_book hz
  have law (i) : (x i).law = (y i).law := by
    refine MeasureTheory.Measure.ext_of_Ici _ _ fun t => ?_
    unfold y
    rw [← MeasureTheory.ofReal_measureReal, ← MeasureTheory.ofReal_measureReal (μ := (y i).law),
      Score.law_real_Ici, Score.law_real_Ici, Panel.ge_book, ← (V.view i).slice (hm i t),
      (V.view i).showCut.rk_apply, (V.view i).scale, V.unit, one_mul,
      (L.lens i).plain.rk_copy]
  have moment (i) : (x i).pair (x i) = (y i).pair (y i) := by
    rw [Score.pair_self_eq_integral, Score.pair_self_eq_integral, law]
  have hx : U.SL2Bounded 1 x := by
    simpa only [UFrame.SL2Bounded, moment] using hy.sl2Bounded
  obtain ⟨f,hf⟩ := (X.win w).lim.exists_weakRep hx
  have he := V.show_plain hz (f := f) (c := fun i => (x i).ge)
    ⟨hf.hasScore.lower, hf.hasScore.upper⟩
    (fun t => .of_forall fun i => hm i t)
  refine ⟨f,hf.hasScore,?_⟩
  have en : f.pair f = (P.book z).pair (P.book z) := by
    rw [← Score2.pairing_eq, ← Score2.pairing_eq, ← he, V.isometry.pairing V.zero,
      L.plain.pairing_copyFlag]
  simpa only [moment, en] using hy.moment

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Views

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Sight Langlands.EN _root_.Filter

variable [Env] {r : Run}

abbrev Run.Army.files (A : r.Army) :=
  Manifest r (X := A.reel) (fun i => (A i).signals)

namespace Manifest

variable {A : r.Army} (m : A.files)
  {w v : ℕ → PosReal} {θ : r.Ship}
  (a : Polarity)
  {T : (i : ℕ) → m.bay.Mark i → Lab finiteKit}
  (q : ∀ i j, Piece (.ofFinite (r.Page i)) (T i j))

private def radio : m.bay.Radio := fun w => {
  pos := fun θ f => Function.invFun (m.views w).showFlag ((m.play w).pos θ f)
  neg := fun θ f => Function.invFun (m.views w).showFlag ((m.play w).neg θ f)
}

private def clip : ∀ i, m.bay.Mark i → BookPoint (r.Page i) :=
  fun i j => (q i j).pagePoint a

private lemma calm_clip : (m.desk w).Calm (m.clip a q) := by
  cases a
  · exact m.calm_point w (fun i j => (q i j).reading)
  · exact m.calm_neg w (fun i j => (q i j).compl.reading)

private def Singing (z : m.bay.B.Path → (A.reel.win w).Flags) : Prop :=
  ∀ p : m.bay.B.Path, (A.reel.win w).Rep
    (fun i => (A i).screen.lineFlag a (q i (p i)) (w i))
    (z p)

variable {a q}

private lemma internal {z : m.bay.B.Path → (A.reel.win w).Flags}
    (hz : m.Singing a q z) : (A.reel.win w).Internal z :=
  ⟨fun i j => (A i).screen.lineFlag a (q i j) (w i),hz⟩

private def back (w) (θ : r.Ship) (a) (q : ∀ i j, Piece (.ofFinite (r.Page i)) (T i j)) :=
  Function.invFun (m.views w).showFlag
    ((m.desk w).eval (m.high w θ) (m.clip a q))

variable [Panel.Session.API] [Panel.EvalAPI] [CutRepAPI]

private lemma render_eq (h : m.bay.Resident w θ)
    {z : m.bay.B.Path → (A.reel.win w).Flags} (hz : m.Singing a q z) :
    (m.views w).showFlag ((m.routing.patch θ).render w z) =
      (m.desk w).eval (m.high w θ) (m.clip a q) := by
  rw [GradeSeq.Patch.render_eq _ (m.sound.patch h)]
  exact (m.lanes w θ).show_roll (m.sound.full h) (m.calm_clip a q)
    (m.internal hz)
    (c := fun i j => ((A i).screen.lineFlag a (q i j) (w i)).ge)
    (fun p => (hz p).cuts)
    (fun t => .of_forall fun i j => (A i).mark ..)

private lemma back_eq (h : m.bay.Resident w θ)
    {z : m.bay.B.Path → (A.reel.win w).Flags} (hz : m.Singing a q z) :
    m.back w θ a q = (m.routing.patch θ).render w z := by
  rw [back, ← m.render_eq h hz]
  exact Function.leftInverse_invFun (m.views w).isometry.injective _

private lemma hears : Bay.Hears A m.routing m.radio := by
  intro a w θ h T q z hz
  have e := (m.back_eq (a := a) (q := q) h hz).symm
  cases a <;> exact e

variable [Panel.BookAPI] (a q)

omit [Panel.EvalAPI] [CutRepAPI] in
private lemma sings (w : ℕ → PosReal) :
    ∃ z : m.bay.B.Path → (A.reel.win w).Flags, m.Singing a q z := by
  refine Classical.skolem.mp fun p => ?_
  exact (m.views w).limit_of_mark ((m.calm_clip a q).mild p)
    (fun i t => (A i).mark ..)

private lemma show_back (h : m.bay.Resident w θ) :
    (m.views w).showFlag (m.back w θ a q) =
      (m.desk w).eval (m.high w θ) (m.clip a q) := by
  obtain ⟨z,hz⟩ := m.sings a q w
  rw [m.back_eq h hz, m.render_eq h hz]

private lemma grades_back (sm : SmoothingAPI.{0}) (D : WidthDiv UFrame.omega w v)
    (hw : m.bay.Resident w θ) (hv : m.bay.Resident v θ) :
    m.bay.S.Grades D (m.back w θ a q) (m.back v θ a q) := by
  obtain ⟨z,hz⟩ := m.sings a q w
  obtain ⟨y,hy⟩ := m.sings a q v
  rw [m.back_eq hw hz, m.back_eq hv hy]
  refine (m.routing.patch θ).grades_render (m.sound.patch hw) (m.sound.patch hv)
    (m.internal hz) (m.internal hy) fun p => ?_
  exact BTProb.grades_rayFlag sm D
    (.of_forall fun i => (A i).solid.isBTRay a (q i (p i))) (hz p) (hy p)

omit [Panel.Session.API] [Panel.EvalAPI] [CutRepAPI] [Panel.BookAPI] in
private lemma factor (f : m.bay.Scan) :
    ∃ T : (i : ℕ) → m.bay.Mark i → Lab finiteKit,
      ∃ q : ∀ i j, Piece (.ofFinite (r.Page i)) (T i j),
      f = (fun i j => (q i j).reading) := by
  choose T q h using fun i j =>
    Reading.exists_piece (A := .ofFinite (r.Page i)) (f i j)
  exact ⟨T,q,(funext fun i => funext (h i)).symm⟩

private lemma repeats (sm : SmoothingAPI.{0}) : m.bay.Repeats m.radio where
  grades {_ _} d {_} hw hv f := by
    obtain ⟨T,q,rfl⟩ := m.factor f
    exact ⟨m.grades_back .pos q sm d hw hv,
      m.grades_back .neg (fun i j => (q i j).compl) sm d hw hv⟩

private lemma show_pos (h : m.bay.Resident w θ) (f : m.bay.Scan) :
    (m.views w).showFlag ((m.radio w).pos θ f) = (m.play w).pos θ f := by
  obtain ⟨T,q,rfl⟩ := m.factor f
  exact m.show_back .pos q h

private lemma show_neg (h : m.bay.Resident w θ) (f : m.bay.Scan) :
    (m.views w).showFlag ((m.radio w).neg θ f) = (m.play w).neg θ f := by
  obtain ⟨T,q,rfl⟩ := m.factor f
  exact m.show_back .neg (fun i j => (q i j).compl) h

/-- Deploy from the desk argument and local Jensen condition. -/
theorem mustered (sm : SmoothingAPI.{0}) (hc : m.Cashbox)
    (hj : m.routing.Jensen (fun i => (A i).bank)) :
    Mustered r := by
  refine ⟨A,m.bay,m.routing,m.radio,m.sound,hj,m.hears,m.repeats sm,?_,?_⟩
  · intro w θ h j s a ha z
    have e := hc.masks w θ h j s a ha ((m.views w).showFlag z)
    have hd : dist ((m.views w).showFlag z) 0 = dist z 0 := by
      rw [← (m.views w).zero, (m.views w).isometry.dist_eq]
    simpa only [← fun k => m.show_pos (h k), (m.views w).isometry.pairing (m.views w).zero,
      hd] using e
  obtain ⟨x,hx⟩ := hc.funds
  have := CutRepAPI.complete (m.bay.S.win m.W₀)
  obtain ⟨y,hy⟩ := hx.pull (S := m.radio m.W₀) (m.views m.W₀).isometry (m.views m.W₀).zero
    (fun θ => m.show_pos (m.resident_W₀ θ)) (fun θ => m.show_neg (m.resident_W₀ θ))
  obtain ⟨d⟩ := m.divide
  have g θ := (m.repeats sm).grades d (m.resident_W₀ θ) (m.bay.resident_W₁ θ)
  exact ⟨_,hy.grade d (fun θ f => (g θ f).1) (fun θ f => (g θ f).2)⟩

end Manifest

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

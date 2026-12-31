module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Glass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.GlobeSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Ovation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Plug
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Station

/-!
# Reading continuity from a field curve only
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open _root_.CategoryTheory Sites Apiary Radio _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape

variable {k : Type} [Field k]


section Instrument
open Forms Monitor

variable [Points k] (D : Radio.Clock k)
  {i : Type} [Fintype i] [DecidableEq i]

/-- Detected stage. -/
def names (X : Radio.Clock k) : Set Nat.Primes := {p | filterPanel X p ≠ ⊤}

/-- Read coefficient continuity. -/
def doppler (V : FrameLaw D.floor i) : Prop :=
  ∃ I : Cof, names D = I.val ∧
    ∃ a, ear D (burst (fun n => filterPanel D (I.enumerate n)) True) V True a

end Instrument

open Canvas Songbook

variable {l : Type} [Field l] {D : Radio.Clock k} {e : Retag k l}
  {C : Canvas l} (L : C.Card)
  {I : Cof} {K : OpenSubgroup C.K} (a : C.Here K (stageId I))

/-- The field stage with flow. -/
abbrev venue : Clock l :=
  chamber (D := stage C.span I) (lensLeaf L a)

variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

/-- Field linearization in this presentation. -/
abbrev optics (V : TimedVerse a i) : FrameLaw (venue L a).floor i :=
  globe (radioPanel L V)

variable (r : Link e D (venue L a))

def Matched (V : TimedVerse a i) (W : FrameLaw D.floor j) : Prop :=
  Alike ((optics L a V).view r.below).single W.single

theorem pull_match (V : TimedVerse a i) :
    Matched L a r V ((optics L a V).view r.below) :=
  Alike.refl _

abbrev flyers : Forms.Markings (venue L a).site :=
  fun n => liftPatch _ (rightMarks C.span I I.enumerate n)

variable {L a r}

theorem finds (l : Lamps C.span) (g : r.Dense) :
    names D = I.val ∧ see r.top (flyers L a) = fun n => filterPanel D (I.enumerate n) := by
  have := (show IsDenseView r.top from g)
  have m := l.illuminated I (S := (stage C.span I).deck) (fun V => (last C.span I).rotate V)
  have h p := located r g (glass_chamber _ (m p).1)
  refine ⟨Set.ext fun p => ?_,funext fun n => h _⟩
  change filterPanel D p ≠ ⊤ ↔ _
  have top W : Display.Patch.view W r.top = ⊤ ↔ W = ⊤ :=
    show Display.Patch.viewIso r.top W = Display.Patch.viewIso r.top ⊤ ↔ _
      from (Display.Patch.viewIso r.top).injective.eq_iff
  rw [← h, Ne, top, liftPatch, up_top]
  exact (m p).2.1

open Forms Retune Monitor
variable [Points k] [Points l] {U : C.Scorebook}

variable [HaveOmega k] [HaveOmega l] [HaveComponent k] [HaveComponent l]

private theorem from_venue [Fintype (Leaves K)] [DecidableEq (Leaves K)]
    (t : Tune e false) (g : r.Dense)
    (h : Ovation C.span U) (V : TimedVerse a i) :
    ear D (burst (see r.top (flyers L a)) True) ((optics L a V).view r.below)
      (Strong U L V) (measurement U L V) := by
  have := (show IsDenseView r.top from g)
  rw [burst_view]
  refine (aerial t.sound r _).transmit g ?_ _ ?_
  · exact burst_exact (fun n X => h.principal I n ((down _).obj X)) _
  · have eq : burst (flyers L a) True =
        (burst (rightMarks C.span I I.enumerate) True).restrict (down _) := burst_sheet ..
    rw [eq]
    refine globe_sample ?_ (burst_exact (h.principal I) True)
    rw [← h.agrees]
    exact sample_timed U L V

/-- Field-only intrinsic continuity. -/
theorem intrinsic (lights : Lamps C.span)
    (t : Tune e false) (g : r.Dense)
    (h : Ovation C.span U)
    {H : Harmonic C.K} (q : Audition U L (sound H)) (d : Resounds (sound H))
    {V : TimedVerse a i} {W : FrameLaw D.floor j}
    (m : Matched L a r V W) :
    doppler D W ↔ Continuous (fun t : Time => beat V (Disc.of t)) := by
  classical
  let := Fintype.ofFinite (Leaves K)
  rw [q.continuity d rfl]
  obtain ⟨n,e⟩ := finds lights g
  obtain ⟨f,b,p,s⟩ := m
  have sample := Sample.change f b (from_venue t g h V)
    (fun X x => congrArg (fun m => m.val X x ()) p)
    (fun X x => congrArg (fun m => m.val X x ()) s)
  rw [e] at sample
  refine ⟨?_, fun k => ⟨I,n,_,(eq_true k) ▸ sample⟩⟩
  rintro ⟨J,n',_,s⟩
  obtain rfl : I = J := Subtype.ext (n.symm.trans n')
  exact (sample.unique s).1.mpr trivial

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

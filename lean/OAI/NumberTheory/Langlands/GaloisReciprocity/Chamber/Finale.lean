module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Ballet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Attune
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rates
import OAI.NumberTheory.Langlands.CAT0Sector

/-! Kinetic conditions realized. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

lemma hum_opp {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score2 L} {v : ℝ} (h : Hum F v) (k : Hum G v)
    (o : F.pair G + G.pair G = 0) :
    F + G = 0 := by
  rw [← dist_eq_zero]
  have e := pairing_coneAdd_self F G
  rw [pairing_self, Score2.coneAdd_eq] at e
  simp only [Score2.pairing_eq, h.pair_self, k.pair_self] at e o
  nlinarith

variable [Gr.VelocityKit] {ι : Type} [Fintype ι]

namespace Podium
variable {z : Choir m s ι} (p : Podium z)

def Opposed (D C : p.b.End) (b : I → Bins) : Prop :=
  ∀ {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (x : p.Screened L b),
    x.voice.ok D → x.voice.ok C → x.voice.out D + x.voice.out C = 0

lemma opposed {D C : p.b.End} {v} (h : p.Pass D C v) :
    ∀ᶠ b in Bins.many U, p.Opposed D C b := by
  filter_upwards [p.reads h.gaussD h.gaussC,p.reads h.gaussC h.gaussC] with b d c
  intro L _ _ _ x l k
  exact hum_opp (x.voice.hum l h.gaussD) (x.voice.hum k h.gaussC)
    (h.right (d x l k) (c x k k))

end Podium

namespace Gala
variable [DecidableEq ι] {z : Choir m s ι} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)

variable {X : Crumb} {w} (fit : X.mass < w) (k : ι)

lemma dry_row
    (h : (z.dry j X).Opposed (z.spark j X k .low) (z.anchor j X k .low) b) :
    (a.dry fit).voice.Row k (z.dRow j X) := by
  have g := a.dry_ok (z.aria_sung k a.center .low) fit
  constructor
  · rwa [z.d_row]
  · rw [z.d_row]
    exact h _ g ((a.dry fit).voice.ok_axis ..)

lemma dry_col
    (h : (z.dry j X).Opposed (z.spark j X k .high) (z.anchor j X k .high) b) :
    (a.dry fit).voice.Column k (z.dKick j X) := by
  have g := a.dry_ok (z.aria_sung k a.center .high) fit
  constructor
  · rwa [z.d_col]
  · have e : (-Thermal.polarity .high) = 1 := neg_neg 1
    rw [z.d_col, ← e, add_comm]
    exact h _ g ((a.dry fit).voice.ok_axis ..)

omit [DecidableEq ι] in
lemma dry_hidden
    (h : (z.dry j X).Opposed ((z.dry j X).b.hidden 1) ((z.dry j X).b.hidden (-1)) b) :
    (a.dry fit).voice.Hidden :=
  h _ ((a.dry fit).voice.ok_hidden _) ((a.dry fit).voice.ok_hidden _)

end Gala

public theorem overture : Overture := by
  intro I U E _ _ m s ι _ _ z j hc
  have g (q : Side) : ∀ᶠ b in Bins.many U, ∀ X k,
      (z.dry j X).Opposed (z.spark j X k q) (z.anchor j X k q) b := by
    refine Bins.many_forall Programs.box fun X => Bins.many_forall Programs.countable fun k => ?_
    exact (z.dry j X).opposed (z.pass X k q hc)
  have e : ∀ᶠ b in Bins.many U, ∀ X,
      (z.dry j X).Opposed ((z.dry j X).b.hidden 1) ((z.dry j X).b.hidden (-1)) b :=
    Bins.many_forall Programs.box fun X => (z.dry j X).opposed (z.hidden_pass j X)
  filter_upwards [g .low,g .high,e] with b l h d
  intro a
  exact ⟨⟨fun fit => (a.dry fit).tunes,
    fun fit k => a.dry_row fit k (l _ _),
    fun fit k => a.dry_col fit k (h _ _),
    fun fit => a.dry_hidden fit (d _)⟩,
    fun fit _ hw => (a.wet hw fit).tunes⟩

namespace Choir
variable (z : Choir m s ι) (r : Stencil ι z.n) (j : I → ℕ)

def ConcertPitch (b) :=
  ∀ X W c l (t : Set ι),
    (z.wet j X W).Reads (z.hear j r W X c l) ((z.wet j X W).cold t) b

lemma concert_pitch :
    ∀ᶠ b in Bins.many U, z.ConcertPitch r j b := by
  unfold ConcertPitch
  refine Bins.many_forall Programs.box fun X => Bins.many_forall Programs.window fun W => ?_
  refine Bins.many_forall Programs.countable fun c => Bins.many_forall Programs.countable fun l =>
    Bins.many_forall Programs.countable fun t => ?_
  exact (z.wet j X W).reads ((z.wet j X W).gauss_hot _) ((z.wet j X W).gauss_cold _)

variable {z r j} {b : I → Bins} (q : z.ConcertPitch r j b) (a : Gala z j b)
include q

variable {W : Window} (hw : W.p ∈ z.S)
  {X : Crumb} {w} (fit : X.mass < w)

lemma gap_right (c l : ℤ) (t : Set ι) :
    Gr.RightLimit U (z.fork j r W X c l t)
      (a.gap r fit hw (fun i => under s j W.p c i - l) t - t.ncard) := by
  rw [Gala.gap, Voice.gap, add_sub_cancel_left]
  exact q X W c l t (a.wet hw fit) (a.wet_ok hw fit _) (a.wet_ok hw fit _)

lemma calm (h : z.Watch j) : a.Calm r := by
  intro W hw X w fit l Y v w' fit' c t
  have d := h.right r hw v c t (gap_right q a hw fit c 0 t) (gap_right q a hw fit' c l t)
  simp only [sub_zero] at d
  exact sub_left_inj.mp d

end Choir

public theorem ballet : Ballet := by
  intro I U E _ _ m s ι _ _ z r _
  obtain ⟨j, hj, h⟩ := z.watch
  exact ⟨_, hj, (z.concert_pitch r j).mono fun _ q a => Choir.calm q a h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

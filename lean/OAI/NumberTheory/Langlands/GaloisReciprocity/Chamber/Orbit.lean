module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Ballet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Almanac
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
On visits, weather control of finite-time costs used for
pairing deep palettes with marker cooling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}
variable {ι : Type} [Fintype ι]

namespace Podium
variable {z : Choir m s ι} (p : Podium z)

def hot (u) := p.b.stack Set.univ u 1
def cold (a) := p.b.stack a 0 (-1)

lemma gauss_hot (u) :
    p.b.Gauss (p.hot u) (Set.univ : Set ι).ncard :=
  (z.rates p.pane).gauss_stack ..

lemma gauss_cold (a : Set ι) :
    p.b.Gauss (p.cold a) a.ncard := by
  have h := ((z.rates p.pane).pile a 0).gauss (-1)
  rw [neg_sq,one_pow,one_mul] at h
  exact h

/-- Evaluate a tag-pairing from the actual bass along
the ray in the second direction. -/
def tone (D E' : p.b.End) (t : ℝ) (i) :=
  (p.bass i + (p.see E' i).scale t).pair (p.see D i)

lemma see_cold {i} (h : (p.X i).Sound) (a) :
    p.see (p.cold a) i = (p.X i).adjoin 0 ((z.flute i).frost a) := by
  change (p.X i).draw (fun _ => (z.flute i).mount ((z.flute i).b.coolOn a)) = _
  rw [h.draw_const,Flute.frost_lift, Screen.play_run, Screen.zero_adjoin]


lemma _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.bass_shift {S : Static} (X : Screen S)
    {A B} (F : X.Flag A) (D E : S.Flag B) (t) :
    X.adjoin F D + (X.adjoin 0 E).scale t = X.adjoin F (D + E.scale t) := by
  rw [← Screen.adjoin_scale, ← Screen.adjoin_add]
  congr 1
  apply Score2.toScore_injective
  simp

lemma tone_cold {i} (h : (p.X i).Sound) (D a t) :
    p.tone D (p.cold a) t i =
      ((p.X i).base (z.freeze a t i)).pair (p.see D i) := by
  rw [tone,p.see_cold h,bass,Stage.base,bass_shift]
  rfl

end Podium

namespace Choir

open ArithmeticIntersections

variable (z : Choir m s ι) (j : I → ℕ) (r : Stencil ι z.n)
  (W : Window) (X : Crumb) (c l : ℤ)

/-- From pitch l, listen to deep palette c. -/
abbrev hear :=
  (z.wet j X W).hot (r.play (z.palette j X W (fun i => under s j W.p c i - l)))

abbrev interval (a) :=
  (z.wet j X W).tone (z.hear j r W X c l) ((z.wet j X W).cold a)

variable (a : Set ι) (t : ℝ)

local notation "piece" => z.chart W (fun k => c - Fin.val (r.slot k)) a t

lemma see_hear (i) :
    (z.wet j X W).see (z.hear j r W X c l) i =
      ((z.wet j X W).X i).draw ((piece i).hot ∘ (z.ap j X W i).rays (current W.p (j i)+l)) := by

  rw [Podium.see]
  congr 1
  funext pane
  let G := fun u => (z.flute i).mount ((z.flute i).b.heatOn Set.univ u)
  let H := fun d => (z.r i).f.row ((z.ap j X W i).addr d pane)
  change G (fun k => H (under s j W.p c i - l - (r.slot k).val)) =
    G (fun k => H ((s i).deep W.p (c - (r.slot k).val) - (current W.p (j i)+l)))
  congr 1
  funext k
  refine congrArg H ?_
  unfold under Scale.deep
  abel


lemma now (hw : W.p ∈ z.S) (b : Arc)
    (e : (X.relax crumb_le).band = pitched W.p b l) (i) :
    (piece i).now (z.y i) (z.sky i) W (j i) b l X.age =
      -z.interval j r W X c l a t i -
        (z.freeze a t i).pair ((z.flute i).frost Set.univ) := by
  have hp := z.ap_sound j hw X i
  have s : ((z.wet j X W).X i).Sound := hp.sound
  have eq : pitchedBox W.p b l X.age = X.relax crumb_le :=
    Box.ext e.symm (pitch_age _ _ _ X.pos)
  rw [Reading.now,eq,interval,Podium.tone_cold _ s,z.see_hear j r W X c l a t i]
  exact Flute.charge_static hp (z.freeze a t i) _ Set.univ _

variable {z j X W l t}

/-- Bass pairings at the two visited positions differ by an
infinitesimal, for every intermediate time. -/
lemma Watch.match_tone (h : z.Watch j) (hw : W.p ∈ z.S) {Y} (v : Visit W.p X l Y)
    (ht : 0 ≤ t) :
    Tendsto (fun i => z.interval j r W X c 0 a t i - z.interval j r W Y c l a t i)
      U.f (𝓝 0) := by
  let b := (X.relax crumb_le).band
  have len : b.len ≤ finalBandwidth :=
    X.band.short.trans (by norm_num [crumb, finalBandwidth])
  refine (h hw (fun k => c - (r.slot k).val) a ht len l 0 Y.pos v.2).congr ?_
  intro i
  rw [z.now j r W Y c l a t hw b v.1,
    z.now j r W X c 0 a t hw b (pitch_zero ..).symm]
  abel

end Choir
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

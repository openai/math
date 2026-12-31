module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Bar

/-!
# Sublinear chromatic score
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open MGL Wall Gale TurnPlan
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)
open Filter

lemma box_pos {s : ℝ} (hs : 0 < s) : Pos (box s s : a.Tuple) := by rintro (_|_) <;> exact hs

def Stage.Small (g : a.Stage) (L : ℝ) : Prop :=
  ∃ e ∈ g.labels, ∃ v, Synch 1 (a.center g.z) v ∧ g.u e v ≤ g.floor + L

lemma Stage.score_small {g : a.Stage} {L} (h : g.Small L) :
    g.score c (box 1 1) ≤ L*1 := by
  obtain ⟨e,he,v,hv,h⟩ := h
  rw [show a.center g.z = a.color g.z 0 0 by rw [color_zero,bent_zero]] at hv
  obtain ⟨x,hx,rfl⟩ := (c.in_zero _).fill (box_pos zero_lt_one) zero_lt_one
    (by rintro (_|_) <;> exact le_rfl) hv
  have le := g.paid (box_pos zero_lt_one) he 0 hx
  rw [Stage.raw] at le
  linarith

namespace Chroma

private def stream (L : ℝ) : Filter (a.Tuple → ℝ) where
  sets := {s | ∃ t, ∀ g : a.Stage, TagSynch t g.z c.z → g.Small L → g.score c ∈ s}
  univ_sets := ⟨0,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨_,h⟩ le
    exact ⟨_,fun g hz hs => le (h g hz hs)⟩
  inter_sets := by
    rintro _ _ ⟨s,h⟩ ⟨t,k⟩
    exact ⟨max s t,fun g hz hs => ⟨h g (hz.mono (le_max_left ..)) hs,
      k g (hz.mono (le_max_right ..)) hs⟩⟩

variable {c}

private lemma works (h : c.PlaysBars) (L) :
    a.octave.Works (p.val-1) (c.stream L) where
  mix := ⟨0,fun g _ _ => g.mix c⟩
  flat _ _ ht hs _ := ⟨0,fun g _ _ => g.flat c ht (by linarith)⟩
  turns i b _ r := by
    obtain ⟨t,le,bar⟩ := h i b r
    exact ⟨t,le,t,fun g hz _ => bar.turn g hz⟩

lemma sublinear (h : c.PlaysBars) (L : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ r, ∀ g : a.Stage, TagSynch r g.z c.z → g.Small L →
      g.score c (box t t) ≤ ε*t := by
  have q : (0 : ℝ) < p.val - 1 := sub_pos.mpr (by exact_mod_cast p.prop.one_lt)
  have := a.key_nonempty
  have small : ∀ᶠ f in c.stream L, f (box 1 1) ≤ L * 1 :=
    ⟨0,fun _ _ hs => Stage.score_small c hs⟩
  exact a.octave.sublinear (works h L) q (a.discount_big c.big) zero_lt_one small ε he

lemma fade (h : c.PlaysBars) (L : ℝ) {ε} (he : 0 < ε) :
    ∃ t ≥ interval p, ∃ T ≥ t, ∀ g : a.Stage, TagSynch T g.z c.z → g.Small L →
      ∃ e ∈ g.labels, ∃ b v, Synch t (a.cm (a.bent b) g.z) v ∧
        g.u e v ≤ g.floor + ε*t := by
  obtain ⟨t,⟨r,f⟩,ht⟩ := ((sublinear h L (half_pos he)).and
    (eventually_ge_atTop (interval p))).exists
  refine ⟨t,ht,max t r,le_max_left ..,fun g hz hs => ?_⟩
  have pos : 0 < t := (interval_pos p).trans_le ht
  obtain ⟨e,he,b,x,hx,lt⟩ := g.pick ((f g (hz.mono (le_max_right ..)) hs).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self he) pos))
  refine ⟨e,he,b,a.color g.z b x,?_, by simpa only [Stage.raw,add_comm] using lt.le⟩
  rw [← color_zero]
  exact ((hx.soft (box_pos pos)).like pos
    (fun k => by rw [Pi.zero_apply,sub_zero]; exact (c.in_box _ _).mp hx k) _ _).symm

end Chroma
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

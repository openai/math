module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Choir
public import OAI.NumberTheory.Langlands.VelocityGaussian
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice
import OAI.NumberTheory.Langlands.Swizzle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Making Voices

Bake-grade readings on one pane stage. Feed endpoint tags on a
bank into its stage, then read the resulting velocity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}
variable {ι : Type} [Finite ι] (z : Choir m s ι)

structure Podium where
  pane : I → Type
  [finite (i) : Fintype (pane i)]
  X : ∀ i, Stage (z.g i).S (pane i) (z.r i).a.A

attribute [instance] Podium.finite

namespace Podium

open Analysis.Langlands

variable {z} (p : Podium z)

abbrev b := z.rig p.pane
abbrev L (i) := (p.X i).Cut (z.flute i).Big
abbrev Lineup := ∀ i, Score2 (p.L i)

def base : p.Lineup := fun i => (p.X i).base (z.soft i)
def bass : p.Lineup := fun i => (p.X i).base (z.bath i)
def see (D : p.b.End) : p.Lineup :=
  fun i => (p.X i).draw (fun k => (z.flute i).mount (D i k))
abbrev fold (g : z.Auto) (i) := (p.X i).push ((z.flute i).fold (g i)).port

structure Warm : Prop where
  sound : ∀ᶠ i in U.f, (p.X i).Sound ∧ (p.X i).rank = 1
  bounded : ∀ᶠ i in U.f, (p.base i).Bounded

namespace Warm
variable {p} (h : p.Warm)
include h
open ProbabilityTheory


variable {D E' : p.b.End} {v : ℝ}

lemma law (a : p.b.Gauss D v) :
    ∃ t : I → NNReal, Tendsto t U.f (𝓝 v.toNNReal) ∧
      ∀ᶠ i in U.f, (p.see D i).law = gaussianReal 0 (t i) := by
  obtain ⟨r,s,g⟩ := a
  refine ⟨_, (continuous_real_toNNReal.tendsto _).comp s, ?_⟩
  filter_upwards [h.sound,g] with i k u
  exact draw_law k.1 k.2 (fun j => (Rack.law_run ..).trans (u.2 j))

lemma approx (a : p.b.Gauss D v) : Bins.Approx U (p.see D) := by
  obtain ⟨_,t,g⟩ := h.law a
  exact .gaussian t g

lemma add (D E' : p.b.End) : ∀ᶠ i in U.f, p.see (D+E') i = (p.see D + p.see E') i := by
  filter_upwards [h.sound] with i k
  simp [see, Flute.mount, k.1.draw_add]

lemma scale (D : p.b.End) (t : ℝ) :
    ∀ᶠ i in U.f, p.see (fun i k => (D i k).scale t) i = (p.see D i).scale t := by
  filter_upwards [h.sound] with i k
  simp [see, Flute.mount, k.1.draw_scale]

lemma pair (l : p.b.PairLower D E' v) (c) (hc : c < v) :
    ∀ᶠ i in U.f, c ≤ (p.see D i).pair (p.see E' i) := by
  filter_upwards [h.sound, l c hc] with i k u
  exact draw_pair_left k.1 k.2 (fun j => (u j).trans_eq (Rack.pair_run ..).symm)


lemma move (g : z.Auto) (D : p.b.End) (t : ℝ) :
    ∀ᶠ i in U.f, (p.see (p.b.move g D) i).ge t = p.fold g i ((p.see D i).ge t) := by
  filter_upwards [h.sound] with i k
  have e : p.see (p.b.move g D) i =
      (p.X i).run ((z.flute i).fold (g i)).port (p.see D i) := by
    simp only [see, run_draw k.1]
    congr 1
    funext l
    exact ((z.flute i).fold_mount ..).symm
  rw [e,Rack.ge_run]

end Warm

lemma gauss_move (g : z.Auto) {D : p.b.End} {v : ℝ} :
    p.b.Gauss (p.b.move g D) v ↔ p.b.Gauss D v := by
  simp [Rig.Gauss,Rig.move,Bank.move]

variable (M : Type) [CompleteLattice M] [Ranked M]

/-- Access corresponding to a single podium.
By Bake, static levels are visible; here we ask in velocity form. -/
structure Screened [CutOK M] (bin : I → Bins) where
  a : GradeAccess p.L M
  warm : p.Warm
  tuned : a.Tuned U p.base bin
  static (D : p.b.End) : (∀ i k l, D i k = D i l) →
    Bins.Approx U (p.see D) → a.Ready (a.vel (p.see D))
  turn (g : z.Auto) : Swizzle a (p.fold g)


namespace Screened
variable {p} {M} [CutOK M] {bin : I → Bins} (x : p.Screened M bin)
variable {D E' : p.b.End} {v w : ℝ}

def Ok (D : p.b.End) : Prop :=
  ∀ ⦃v⦄, p.b.Gauss D v → x.a.Ready (x.a.vel (p.see D))

def out (D : p.b.End) := x.a.play (p.see D)

lemma write (d : x.Ok D) (a : p.b.Gauss D v) :
    x.a.Write (x.a.vel (p.see D)) (x.out D) :=
  (d a).write

lemma pair (d : x.Ok D) (e : x.Ok E') (a : p.b.Gauss D v) (b : p.b.Gauss E' w) :
    (x.out D).pair (x.out E') = (x.a.vel (p.see D)).pair (x.a.vel (p.see E')) :=
  (x.tuned.toSound.pair (x.write d a) (x.write e b)).symm

include x in
lemma rank : rk (⊤ : M) = 1 := by
  rw [← x.tuned.write_rk x.tuned.write_top, ← x.tuned.gut_top]
  refine tendsto_nhds_unique (x.tuned.tendsto_rk _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [x.tuned.mass] with i hi
  exact (show (1:ℝ) = 1 * rk (⊤ : p.L i) by rw [hi, mul_one])

variable [Gr.VelocityKit]

lemma ok_scale (t : ℝ) (d : x.Ok D) (a : p.b.Gauss D v) :
    x.Ok (fun i k => (D i k).scale t) := by
  intro _ _
  have h := x.warm.approx a
  rw [x.tuned.vel_congr (h.scale t) (x.warm.scale _ _), x.tuned.vel_scale h]
  exact ⟨_, x.tuned.toSound.scale (x.write d a) t⟩


lemma ok_move (g : z.Auto) (d : x.Ok D) : x.Ok (p.b.move g D) := by
  intro v m
  have a := (p.gauss_move g).mp m
  exact ((x.turn g).play x.tuned.toValid (x.warm.approx a) (d a)
    (x.warm.move g D)).1

def voice : Voice p.b M where
  ok := x.Ok
  out := x.out
  act g := (x.turn g).final
  scale g := (x.turn g).scale
  rank := x.rank
  ok_const h := by
    intro _ m
    exact x.static _ h (x.warm.approx m)
  ok_move g _ d := x.ok_move g d
  ok_scale t _ _ _ d a := x.ok_scale t d a
  ok_add d e a b l eq _ := by
    intro _ _
    have h := x.warm.approx a
    have k := x.warm.approx b
    rw [x.pair d e a b] at eq
    rw [x.tuned.vel_congr (h.add k) (x.warm.add _ _),
      ((x.tuned.vel_gain h k (x.warm.pair l)).2 eq).1]
    exact ⟨_, x.tuned.toSound.add (x.write d a) (x.write e b)⟩
  law d a := by
    rw [← x.tuned.toSound.law (x.write d a)]
    obtain ⟨_,t,g⟩ := x.warm.law a
    exact x.tuned.vel_gaussian t g
  gain d e a b l := by
    rw [x.pair d e a b]
    exact (x.tuned.vel_gain (x.warm.approx a) (x.warm.approx b) (x.warm.pair l)).1
  act_ge g D _ d a t := by
    have w := ((x.turn g).play x.tuned.toValid (x.warm.approx a) (d a)
      (x.warm.move g D)).2
    simp [out, w]


lemma opposed (d : x.Ok D) (e : x.Ok E') (a : p.b.Gauss D v) (b : p.b.Gauss E' w)
    (raw : x.a.vel (p.see D) + x.a.vel (p.see E') = 0) :
    x.voice.out D + x.voice.out E' = 0 := by
  have h := x.tuned.toSound.add (x.write d a) (x.write e b)
  rw [raw] at h
  exact h.unique x.tuned.toSound x.tuned.toSound.zero

end Screened

lemma bass_gap :
    Tendsto (fun i => dist (p.base i) (p.bass i)) U.f (𝓝 0) := by
  have c : s.Close p.base p.bass := z.bass_close.symm.of_dist_le (.of_forall fun i => by
    rw [base,bass,Stage.base,Stage.base,Screen.dist_adjoin_right]
    exact mul_le_of_le_one_left dist_nonneg (p.X i).rank_le_one)
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, ?_⟩
  intro ε hp
  have h : Negligible s.M (U.cls (fun i => dist (p.base i) (p.bass i))) := c
  growth [s.huge, hp, h]



lemma see_marker (D : p.b.Marker) {i} (k : (p.X i).Sound) :
    p.see (p.b.marker D) i =
      (p.X i).adjoin 0 ((z.g i).S.run (.left _ _) (D i)) := by
  simp only [see, Rig.marker, Bank.marker, k.draw_const,
    Flute.mount, Screen.zero_adjoin, ←Screen.play_run]
  simp [←Rack.run_trans, Flute.plug]

lemma see_static (D : p.b.End) (d : ∀ i k l, D i k = D i l) (t : ℝ) :
    ∃ R : ∀ i, (z.g i).S.Cut (z.flute i).Big, ∀ i, (p.X i).Sound →
      (p.see D i).ge t = (p.X i).st (R i) := by
  suffices ∀ i, ∃ r, (p.X i).Sound → (p.see D i).ge t = (p.X i).st r by
    exact ⟨_, fun i => (this i).choose_spec⟩
  intro i
  have : ∃ r, ∀ k, (z.flute i).mount (D i k) = r := by
    rcases isEmpty_or_nonempty ((p.b i).Pane) with h|⟨⟨k⟩⟩
    · exact ⟨0, fun l => isEmptyElim l⟩
    · exact ⟨_, fun l => congrArg _ (d i l k)⟩
  obtain ⟨r,e⟩ := this
  exact ⟨r.ge t, fun h => by simp [see,e,h.draw_const]⟩

end Podium
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber


module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Record.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Flurry
import OAI.NumberTheory.Langlands.LatticeModifications.Crown.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Radio

/-! # Coupling real poses and kitchen replies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

abbrev Seat := (Q s).Pair
abbrev Actor (i) := (s.q i).Pair

def plates {i} (x : Actor s i) : (dyes s).Plates l :=
  fun _ => (x.site false).plate

abbrev guests (a : Seat s) : (g s).Sites (z s) := fun _ => a
abbrev scene := (g s).scene (g s).base (z s)

namespace Record
variable {s} {t : Deck s} (R : Record t)
    {Y : t.D.Rig} (e : R.X.Arrow Y)

open Crochet

set_option backward.isDefEq.respectTransparency.types false in
structure Couplet {i} (x : Actor s i) (y : Y.Fingers) (a : Seat s) : Prop where
  sync : Tags.String.Synch 1 (x.string false) (a.string false)
  same : x.label = a.label
  redeem (j) :
    R.w.Redeems R.χ R.η (e.drop y) fun k f d =>
      Target t.iter {false} (z s) (guests s a) j (R.song k)
        (t.D.A.depth • f) (t.D.A.depth * d)
  signal (n : Y.Notes) :
    letI := t.D.A.D.action
    Y.M.read Y.r t.D.stamp.t (Rise.strings (g s).base (guests s a))
      (t.D.A.D.plaques.diagram (Rise.label (guests s a))) n =
      t.D.A.depth * y.eval n


variable {R}

lemma Ready.couplet (h : R.Ready) {d : Dress} (hd : s.Wears d) :
    ∀ᶠ i in s.U.f, ∀ x : s.sites d i, ∃ (y : Y.Fingers) (a : Seat s),
      R.Couplet e (x.pair hd.slot) y a ∧ ∀ n,
        (G s hd).glimpse (r := s.r) rfl Y n ⟨i,x⟩ = t.D.A.depth * y.eval n := by
  filter_upwards [(G s hd).glides rfl hd.valid 1] with i hi x
  obtain ⟨p,gl⟩ := hi ((G s hd).sites (Finset.Subset.refl _) x)
  let := t.D.A.D.action
  obtain ⟨y,rd,f,hf,_,ht,hy⟩ := t.k.service h.fit e
    (Rise.strings (g s).base p)
    (t.D.A.D.plaques.diagram (Rise.label p))
  have ep : guests s (p ()) = p := funext fun _ => rfl
  refine ⟨y,p (), ⟨gl.synch () false, congrFun gl.label (), ?_, ?_⟩, ?_⟩
  · intro j
    rw [← hy, ep]
    exact h.delivers _ _ (h.voiceReady.requests h.fit p f hf ht j)
  · simp only [ep]
    exact rd
  · intro n
    exact ((G s hd).glimpse_glides rfl x gl Y n).trans (rd n)

variable {e} {i} {x : Actor s i} {y : Y.Fingers} {a : Seat s}

lemma Couplet.sync_window (h : R.Couplet e x y a) (w : l.Window) :
    Tags.String.Synch 1 ((x.window w).string false) ((a.window w).string false) :=
  l.field.shift_link _ h.sync


def Awaits (R : Record t) (v : PieSeason) (u : ℝ) : Prop :=
  ∀ d ≤ t.D.A.depth * (u * (R.K * (v.B * v.B))), d ≤ 1 ∧ ReadyTags (scene s) d

lemma awaits (R : Record t) (v) : ∀ᶠ u in 𝓝[>] (0:ℝ), R.Awaits v u := by
  obtain ⟨d,pos,h⟩ := TagSynch.residual (scene s).tag
  have small : ∀ᶠ u in 𝓝 (0:ℝ), t.D.A.depth * (u * (R.K * (v.B * v.B))) < min 1 d :=
    (continuous_const.mul (continuous_id'.mul continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa using pos))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with u hu b hb
  have le := le_min_iff.mp (hb.trans hu.le)
  exact ⟨le.1,h.mono le.2⟩

lemma Couplet.honors (h : R.Couplet e x y a) {v u} (hv : R.Awaits v u)
    (w : l.Window) : R.Honors v u (e.drop y) (plates s (x.window w)) := by
  intro n d pos high low
  obtain ⟨f,hf,cost,r⟩ := h.redeem (fun _ => w.2.1⁻¹) n d pos high low
  refine ⟨f,hf,cost,fun hd j => ?_⟩
  obtain ⟨le,ready⟩ := hv _ (mul_le_mul_of_nonneg_left hd t.D.A.positive.le)
  apply r ((dyes s).side j) _ _ ⟨(mul_pos t.D.A.positive pos).le,le_rfl⟩ ready
  have sync := (h.sync_window w).mono le
  have p : (s.q i).Presents (plates s (x.window w) j) ((x.window w).string false) :=
    (s.q i).presents_plate ..
  constructor
  · intro k
    rw [p.vertex]
    exact sync.lat k
  · intro k
    rw [p.aux]
    exact sync.aux k

end Record
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff


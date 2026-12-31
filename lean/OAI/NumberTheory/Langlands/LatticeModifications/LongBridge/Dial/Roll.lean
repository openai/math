module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Flat
public import OAI.NumberTheory.Langlands.Bundle

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pass

/-! The roll: windows on a long object. Use only the specification (window projections, identified kernels). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

structure Console (d : Dial g) (X : g.world) where
  bundle : FB d.D
  proj (s : ℝ) : Mor X (d.ι (win s bundle))
  natural {s t : ℝ} (h : s ≤ t) : proj t ≫ₐ d.ι.map (down bundle h) = proj s

instance (X : g.world) : Nonempty (Console d X) :=
  ⟨⟨0, fun _ => 0, fun _ => Mor.zero_seq _ _⟩⟩

structure Console.Right {d : Dial g} (c : Console d X) : Prop where
  epi (s : ℝ) : (c.proj s).Epic
  ker (s : ℝ) : (c.proj s).ker = d.slab X s

def console (X : g.world) : Console d X :=
  Classical.epsilon Console.Right

def roll (X : g.world) : FB d.D :=
  (d.console X).bundle

def clip (X : g.world) (s : ℝ) : Mor X (d.ι (win s (d.roll X))) :=
  (d.console X).proj s

lemma clip_down (X : g.world) (h : s ≤ t) :
    d.clip X t ≫ₐ d.ι.map (down (d.roll X) h) = d.clip X s :=
  (d.console X).natural h

variable {d}

lemma Flat.console (hx : d.Flat X) : (d.console X).Right := by
  apply Classical.epsilon_spec
  let := d.worldTau
  let r : FB.Tower g.world := Pass.tower X hx.deep
  let a : FB.Tower d.D := {
    obj s := ⟨r.obj s, hx.short (d.thick_slab X s)⟩
    down h := r.down h
    trans h k := r.trans h k
    epic h := r.epic h
    exact h := r.exact h
    prefix_exists h := r.prefix_exists h
  }
  exact ⟨⟨a, Pass.cut X, Pass.cut_send X⟩, Pass.cut_epic X, Pass.ker_cut X⟩

lemma Flat.clip_epic (hx : d.Flat X) (s : ℝ) : (d.clip X s).Epic :=
  hx.console.epi _

lemma Flat.ker_clip (hx : d.Flat X) (s : ℝ) : (d.clip X s).ker = d.slab X s :=
  hx.console.ker _

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

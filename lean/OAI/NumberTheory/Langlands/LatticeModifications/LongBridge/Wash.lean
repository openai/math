module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber

/-! Slicing a picker-thin comparison gives a cover. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Rees Filter Supply

variable {I : Type} {B : Machine I} {p : Lamps B} {D : Type} {U : UFrame I}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}
variable {s : Scope μ Ω} (P : Register p s.R D)

open scoped ENNReal Topology

lemma shrink_limit {T I Y : Type} [TopologicalSpace Y] [RegularSpace Y]
    {V : UFrame T} {U : UFrame I}
    {g : T → Y} {f : T × I → Y} {y}
    (h : ∀ t, Tendsto (fun i => f (t,i)) U.f (𝓝 (g t)))
    (k : Tendsto f (V.prod U).f (𝓝 y)) :
    Tendsto g V.f (𝓝 y) := by
  intro s hs
  obtain ⟨c,mem,cl,sub⟩ := exists_mem_nhds_isClosed_subset hs
  have k' : ∀ᶠ t in V.f, ∀ᶠ i in U.f, f (t,i) ∈ c := k mem
  exact k'.mono fun t ht => sub (cl.mem_of_tendsto (h t) ht)

namespace Stamp
variable (k : s.R.Pick)

lemma cost (i : s.R.Year I) (X : (p i.2).C) :
    ((acolyte P k).lamp i).ν X = (p i.2).ν X / μ (s.mask k i.1) := by
  erw [Lamp.ν, Lamp.ν, mul_div_right_comm]
  rfl

variable [Serre.Available.{0}]

lemma wash (u : Station I) {X : ∀ i, (p i).C} {S T : ∀ y : s.R.Year I, Sb (X y.2)}
    (h : Subtle (s.R.station u) (acolyte P k).lamp S T) :
    Covers s k (fun t => (wheel u.U p).fuse.cut fun i => S (t,i))
      (fun t => (wheel u.U p).fuse.cut fun i => T (t,i)) := by
  let f (y : s.R.Year I) :=
    ENNReal.ofReal (((acolyte P k).lamp y).ν ((S y).defect (T y)))
  have lim : Tendsto f (s.R.U.prod u.U).f (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal h
  refine shrink_limit ?_ lim
  intro t
  rw [Fog.ν_cut_defect]
  have pos : 0 < μ (s.mask k t) := s.cell_pos _
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) <|
    ENNReal.Tendsto.div_const (haze.tendsto ..) (.inr (ENNReal.ofReal_pos.mpr pos).ne')
  dsimp [f]
  rw [cost, ENNReal.ofReal_div_of_pos pos]
  rfl

lemma covers (money : Wealth B) {u : Station I} (x y : Stamp B D s)
    (ok : OnBook u.U x.pack) (ok' : OnBook u.U y.pack)
    (f : Tape B x.pack y.pack)
    (pass : (s.lease P u).pass false x.upper y.upper (x.lift y f))
    (k : s.R.Pick) (b : Bool) :
    Covers s k
      (fun t => (wireMap u.U p f).push (x.panel P u.U b t (k t)))
      (fun t => y.panel P u.U b t (k t)) := by
  simp only [wireMap, panel, ← Fuse.cut_push]
  exact wash P k u (X := glow p y.pack)
    (S := fun i => (f.map p i.2).push (x.cells P b _ (k i.1) i.2))
    (T := fun i => y.cells P b _ (k i.1) i.2)
    (x.sends P money y ok ok' f pass k b)

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

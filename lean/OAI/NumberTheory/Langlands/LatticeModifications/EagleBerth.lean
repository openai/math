module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Portal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
# Bringing in ordinary counters

At any stage receiving docks from those ordinary rigs. Compatibility
with the other ordinary counter only needed via their palette data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Supply ClockData Peak AG

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  {F G J : Face}

/-- Ordinary counter. -/
structure Crate (t : EaglePath s) (G : Face) where
  Y : t.D.Rig
  line : (G → ℝ) →ₗ[ℝ] EPicR Y.farm.special.gd
  pigment : (G → ℝ) →ₗ[ℝ] (S.clock.Pigment → ℝ)

namespace Crate

variable (C : Crate t G)

abbrev Q : Counter t.air.shape G :=
  ⟨_,C.Y.farm,C.line⟩

structure Packed : Prop where
  healthy : C.Q.Healthy
  horiz (v) : C.Q.L v = C.Y.farm.hrz (t.air.rows (S.clock.bleed (C.pigment v)))

end Crate

structure Feather.Shows (f : Feather s F) (C : Crate t G) : Prop where
  sub : G ⊆ F
  hue (v) : f.horiz (G.extendTo F v) = S.clock.bleed (C.pigment v)

namespace Summit

variable (σ : Summit t Ω)
variable (f : Feather s F) (d : F → ℚ)
variable (C : Crate t G) (D : Crate t J)
variable {b : Bool} {i : σ.F.I}

abbrev mount (i) := t.air.mount (σ.X i) f d

abbrev ramp (u : σ.Deck b C.Y i) :=
  t.air.ramp (σ.X i) f d C.Q u.transplant

abbrev saddle (u : σ.Deck false C.Y i) (v : σ.Deck true D.Y i) :=
  t.air.saddle (σ.X i) f d C.Q D.Q u.transplant v.transplant

def prices (i) : σ.O.Prices (σ.mount f d i).Q :=
  ⟨f.pigment d, σ.F.bunker.fee i, t.D.stamp.depth⟩

variable {f d C D}

lemma day (i) : (σ.X i).farm.Day (2*t.air.shape.dim) :=
  σ.solid.policy.day i

lemma receives (hc : C.Packed) (hf : f.Shows C) (u : σ.Deck b C.Y i) :
    t.air.Receives (σ.X i) f C.Q u.transplant := by
  refine ⟨hc.healthy, u.phi.ok (σ.day i).good.toRegular hc.healthy.good.toRegular, ?_⟩
  intro v
  rw [hc.horiz, ← hf.hue]
  exact (u.pull_hrz σ.solid.high _).symm

variable {σ}

lemma Sound.good (h : σ.Sound) (hf : f.Good t.rent d) (i) :
    (σ.mount f d i).Good :=
  (h.height i).mount_good (σ.day i) hf

lemma Sound.isRamp (h : σ.Sound) (hf : f.Good t.rent d)
    (hc : C.Packed) (fc : f.Shows C) (u : σ.Deck b C.Y i) :
    (σ.mount f d i).IsRamp (σ.ramp f d C u) :=
  (σ.receives hc fc u).isRamp fc.sub (σ.day i).sees (h.good hf i)

lemma Sound.saddle_good (h : σ.Sound)
    {hx : G → ℚ} {hy : J → ℚ} {c μ} (fit : f.Fit t.rent hx hy c μ)
    (hc : C.Packed) (hd : D.Packed) (fc : f.Shows C) (fd : f.Shows D)
    (u : σ.Deck false C.Y i) (v : σ.Deck true D.Y i) :
    (σ.saddle f (Feather.overhead F hx hy c) C D u v).Good hx hy c :=
  (h.height i).saddle_good (σ.day i) fit (σ.receives hc fc u) (σ.receives hd fd v)

open Filter

variable (σ)

lemma eventually_dock (Y : σ.A.Rig) :
    ∀ᶠ i in σ.F.bunker.skyfilter, Nonempty (Y.Dock (σ.X i)) := by
  filter_upwards [σ.F.bunker.eventually_below (σ.F.port Y)] with i h
  obtain ⟨u⟩ := (σ.F.below_iff ..).mp h
  exact ⟨(σ.F.dock Y).post u⟩

lemma exists_decks (Y Z : t.D.Rig) :
    ∃ i, Nonempty (σ.Deck false Y i) ∧ Nonempty (σ.Deck true Z i) := by
  exact @Eventually.exists _ _ _ σ.solid.policy.neBot
    ((σ.eventually_dock (σ.readmit false Y)).and (σ.eventually_dock (σ.readmit true Z)))

end Summit
end OAI.NumberTheory.Langlands.LatticeModifications

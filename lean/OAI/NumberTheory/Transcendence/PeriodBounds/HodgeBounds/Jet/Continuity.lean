module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ActionContinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Accounts
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Stub
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock

/-!
# The continuity certificate on a songbook

*Arithmetic estimates* Lemma 11.3 and *p-adic Schanuel* analogue.

* `surface`: Accounts produces a sampling surface over *all* titles;
  recording for continuity purposes. So `Ripple` and
  hence `Reverbs` apply for any prescribed complexity.
* `splice`: the title loopData is among these knots (and its inverse).
* `basic`: in particular the ModeEstimates setup through cloud.
* `sound`: uniform continuity in the ModeEstimates setup.

This interface in the common style of ModeEstimates, Accounts.
 CompositeHeights Cue, ModeEstimates, VolumeComparison etc. shape the seam.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open CompositeHeights FourierGates VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter

def pulseLo (k η : ℝ) : ℝ := η / k
def pulseHi [Digit] {V : Chapel} (t : Tent V) (k η : ℝ) : ℝ :=
  (1 + t.C) * (2 * η / k)

/-- The continuity certificate with songbook specialization. -/
structure Sounding : Prop extends Reverbs where
  surface [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {k : ℝ} {D N : ℕ} {budget : ℝ} {fixed : FixedList}
    (h : Accounts t a k D N budget fixed) (norm : t.normalize = true)
    (hl : Lineup k D l) (q : ArithmeticGates t l) (he : q.e = bandRoot V k D)
    (ready : ∀ j, (l j).Ready (q.loopData j).kits t.normalize)
    {i : I} {p : a.Choice i} (hp : a.TunedIn p t.g)
    {S : Bool → ℝ} (hs : Real.exp (-S true) < t.rs) (hz : Real.exp (-S false) < t.rw)
    (L : ℕ) :
    Surface V.sheet t.g.vertices q.podium L p.σ S
  splice [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    (q : ArithmeticGates t l) (j : J) (hinj : Function.Injective (b j).key)
    {ι : Type} (L : ι → ℕ) (v : ι) (d : ℕ) :
    Splice (Nodes V.sheet t.g.vertices q.podium t.normalize d ((1+t.C)*d))
      t.g.beats ((q.loopData j).u L v d)
  basic [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {q : ArithmeticGates t l} (hinj : ∀ j, Function.Injective (b j).key)
    (norm : t.normalize = true)
    {k η : ℝ} (hk : 1 < k) (hη : 0 < η) {n : ℕ}
    {K : Type} [Field K] [NumberField K] {φ : K →+* qbar}
    {N : ℕ} {budget : ℝ} (r : q.Receipt φ N budget)
    (F : Pod ℕ) (ht : F.b.t = VolumeComparison.tick) (hfree : (F.b.U : Filter ℕ) ≤ atTop) :
    ∀ X g, q.Basic φ k η n X g →
      Built V.sheet t.g.vertices q.podium t.g.beats (pulseLo k η) (pulseHi t k η)
        (signal k n) φ F X g

/-- At ModeEstimates scales, any receipt suffices.
No validity needed beyond ready kits. -/
lemma Sounding.sound (h : Sounding) [OperatorBounds] [Digit]
    {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {k η : ℝ} (hk : 1 < k) (hη : 0 < η)
    {D N : ℕ} {budget : ℝ} {fixed : FixedList}
    (acct : Accounts t a k D N budget fixed) (norm : t.normalize = true)
    (hl : Lineup k D l) (q : ArithmeticGates t l) (he : q.e = bandRoot V k D)
    (ready : ∀ j, (l j).Ready (q.loopData j).kits t.normalize)
    {i : I} {p : a.Choice i} (hp : a.TunedIn p t.g)
    {S : Bool → ℝ} (hs : Real.exp (-S true) < t.rs) (hz : Real.exp (-S false) < t.rw)
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {K : Type} [Field K] [NumberField K] {φ : K →+* qbar}
      {N' : ℕ} {budget' : ℝ} (_r : q.Receipt φ N' budget')
      (ℓ : PrescribedBranch K), ℓ.d = q.e → ℓ.S = S →
      ∀ (n : ℕ) (F : Pod ℕ), F.b.t = VolumeComparison.tick → (F.b.U : Filter ℕ) ≤ atTop →
        Reverb M ε δ (signal k n) ℓ (p.σ.comp φ) F (q.Basic φ k η n) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have lo : 0 < pulseLo k η := div_pos hη hk0
  have hi : 0 < pulseHi t k η := by unfold pulseHi; positivity
  obtain ⟨δ, hδ, reverb⟩ := h.reverb
    (h.surface acct norm hl q he ready hp hs hz t.g.beats) lo hi M hε
  refine ⟨δ, hδ, ?_⟩
  intro K _ _ φ _ _ r ℓ hd hS n F ht hfree
  exact (reverb φ ℓ hd hS F (signal_pos hk n)).weaken (h.basic hl.key norm hk hη r F ht hfree)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

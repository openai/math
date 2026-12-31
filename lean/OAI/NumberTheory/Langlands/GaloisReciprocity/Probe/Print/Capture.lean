module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Lead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Flash
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.DipoleLaw
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw

/-!
# Reading the gradient at a spot
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open BlochKato Cal Probability.Langlands.Cov EN Vent LinearAlgebra.Langlands.MatrixTape _root_.Matrix _root_.Filter
open scoped Topology RealInnerProductSpace

/-- Pair compatibility on a label with nonzero light. -/
def Transmission (X : Print K d D) (w : d.Wire D.K) (m : Modulation S)
    (G : Geo finiteKit) {k} (y : TimeGroup (X.C.G k))
    (t : Tone (Strip (D.W k) (Shape d.size))) : Prop :=
  X.lit m (X.C.blur k y) ≠ 0 → ∀ g : S, (X.C.F k).proj g = X.C.record k y →
    ∀ u : D.W k, IsUnit u →
      Vent.Pair G
        (replicateRow (Sq 1) (u • ((w.marker m g).sig k).hot))
        (replicateCol (Sq 1) ((w.marker m g).sig k).cold)
        t (X.temperature m (X.C.blur k y))

namespace Sound

open Probability.Langlands

variable [Hearing] [DecidableEq (Shape d.size)]
    {hd : d.Basic}
    {I : Type} {U : UFrame I} {G : I → Geo finiteKit}
    {k : I → ℕ} {pick : Crayon D k} {c : Loom (X.pack hd) k G}
    {e : ∀ i, Eye (G i) (TimeGroup (X.C.G (k i)))}
    {y : ∀ i, TimeGroup (X.C.G (k i))}
    {t : ∀ i, Tone (Strip (D.W (k i)) (Shape d.size))}

theorem capture (h : X.Sound P w m) (hm : m.Basic)
    (ht : TangentLaw (Shape d.size))
    (hy : Hears (X.pack hd) U k 1 pick c e y (LegList.atPos U k y))
    (hp : ∀ᶠ i in U.f, X.Transmission w m (G i) (y i) (t i))
    (hn : ∀ᶠ i in U.f, X.lit m (X.C.blur (k i) (y i)) ≠ 0) :
    ∃ (j : Herm (Shape d.size) → ℝ) (v : Herm (Shape d.size)),
      (∀ x, Tendsto (fun i =>
        (e i).J (c i (X.stack hd) (exp (-x))) (t i) (y i) -
        (e i).J (c i (X.stack hd) 1) (t i) (y i)) U.f (𝓝 (j x))) ∧
      Tendsto (fun i => X.lit m (X.C.blur (k i) (y i))) U.f (𝓝 v) ∧
      (∀ x, ConcaveOn ℝ Set.univ (fun a : ℝ => j (a • x))) ∧
      ∀ x, HasDerivAt (fun a : ℝ => j (a • x)) ⟪v,x⟫ 0 := by
  obtain ⟨z, s, g, hz, hl, hv, hb, hg⟩ := h.flash hm hn
  have leg : LegList.atPos U k y (fun i => X.C.record (k i) (y i)) z := ⟨rfl, hz, hl⟩
  have tune := (X.pack hd).tunes U k pick (LegList.atPos U k y)
  obtain ⟨a, ha, hc⟩ := h.cold_lead tune leg hg
  obtain ⟨u, a', hu, ha', hh⟩ := h.hot_lead tune leg hg
  have pairs : ∀ᶠ i in U.f, Vent.Pair (G i)
      (replicateRow (Sq 1) (u i • ((w.marker m (g i)).sig (k i)).hot))
      (replicateCol (Sq 1) ((w.marker m (g i)).sig (k i)).cold)
      (t i) (X.temperature m (s,z.2)) := by
    filter_upwards [hp, hn, hb, hg] with i p n b g
    rw [← b]
    exact p n _ g.1 _ (hu i)
  have mod := moderate_of_pair pairs
  have ex := hy.exposure (X.stack hd)
  have law : JLaw U.f G 1 ((photo U 1 c e y).j (X.stack hd)) := ex.jLaw
  refine ⟨fun x => (photo U 1 c e y).j (X.stack hd) t (exp (-x)), _, ?_, hv,
    concave_ray (law.concave mod), ?_⟩
  · intro x
    simpa only [one_mul] using! ex.tendsto mod (exp (-x))
  · let : Unique (Sq 1) := ⟨inferInstance, fun _ => Subsingleton.elim _ _⟩
    refine dipole_deriv (n := Sq 1) ht law hy.wordRate hy.heard.fulfills ha' ha
      ?_ ?_ ?_ hh hc (X.temperature_nonneg hm _) pairs
      (X.lit_eq m (s,z.2)) (h.lit_norm hd hm hz)
    all_goals rw [h.column_dot hd hz]; simp

end Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

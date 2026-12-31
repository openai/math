module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Ballet
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Placed
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray.Placement

/-!
# Rink outing

Price for a fixed tray under arbitrary placements preserving the
distinguished patch. Width threshold before the tray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


namespace Antenna

open FieldSetup Wall Drift

variable [GenericKit.{0}] [VelocityKit.{0}] (a a' : Antenna S B b f t)
  (neut : Neutral a.l.perm (a.s.shape.profile false).word)
  (T : Drift.Tray a.l (a.s.shape.one false neut))

abbrev Positioned {i} (P : T.ι → SeedPatch (a.s.q i) false) (k : T.ι) : Prop :=
  (∃ d, T.Placed (q := a.s.q i) (s := false) (h := neut) P d) ∧
  (P k).root.center.string false ∈ a.s.blotter.center i

def Outing (k : T.ι) (h : a.s.Wears D) (G : Show S f D) (μ : ℝ) : Prop :=
  ∃ᶠ u in 𝓝[>] (0:ℝ), ∃ δ > 0, ∀ W > 0,
  ∀ᶠ i in a.s.U.f, ∀ c, a.On i c → ∀ optic : Optic (a.ear i) S (a.s.stock D i),
    (G (a.s.m D i)).Shows t c optic →
      ∀ P, a.Positioned neut T P k → ∀ base loss, μ ≤ loss k →
        a.s.r.Paint h.slot P (a.s.m D i) a.pulseWeight u base W δ loss
          (fun x => Optic.image optic (u*W) (a.s.music D i x))
          (a.s.stock D i).target

variable {a a' neut T}

lemma Performance.outing
    {R : Finset (a.s.shape.one false neut).Coast}
    (apart : (R : Set (a.s.shape.one false neut).Coast).Pairwise Shape.Coast.Apart)
    {V} (sp : T.Spaced R V)
    {k} (foot : T.foot k = a.s.blot.foot a.l)
    {e : ℕ} (seeds : ∀ y ∈ R, (radio y).Bounded e)
    {N} (tier : T.Level N)
    {h : a.s.Wears D} {G μ}
    (perf : a.Performance h G μ e N V) :
    a.Outing neut T k h G μ := by
  refine perf.mono ?_
  rintro u ⟨δ,hd,go⟩
  refine ⟨δ,hd,fun W hw => (go W hw).mono ?_⟩
  rintro i doYear c on optic watch P ⟨⟨d,pl⟩,origin⟩ base loss ok ι _ count
  refine doYear c on optic watch P k (pl.distinct sp apart) ?_ ?_ ?_ base loss ok count
  · exact fun j => ⟨pl.bounded (seeds _ (sp.mem _)) _,
      (pl.snug tier j).addr⟩
  · constructor
    · exact Option.mem_unique on.1 origin
    · rw [pl.addr,Drift.Tray.addr,foot]
      exact on.2
  · rw [pl.mask,foot]

lemma Ballet.outing [HaveLocale] (ball : a.Ballet a')
    {R : Finset (a.s.shape.one false neut).Coast}
    (apart : (R : Set (a.s.shape.one false neut).Coast).Pairwise Shape.Coast.Apart)
    (z μ : ℝ) (hμ : a.s.u < μ) :
    ∃ W₀ : ℝ, ∀ {D : Dress}, W₀ ≤ D.W →
      ∀ h, a'.s.Wears D →
      ∀ (T : Drift.Tray a.l (a.s.shape.one false neut)) {V}, T.Spaced R V →
      ∀ k, T.foot k = a.s.blot.foot a.l →
        ∃ G : Show S f D, a.Good a' G z ∧ a.Outing neut T k h G μ := by
  obtain ⟨e,seeds⟩ := ((R.eventually_all).mpr (fun y _ => Drift.Tray.eventually_root y)).exists
  obtain ⟨W₀,all⟩ := ball z μ hμ e
  refine ⟨W₀,?_⟩
  intro D large h h' T V sp k foot
  obtain ⟨N,tier⟩ := T.eventually_level.exists
  obtain ⟨G,good,perf⟩ := all D large h h' N V sp.nhd
  exact ⟨G,good, perf.outing apart sp foot seeds tier⟩

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point

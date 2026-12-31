module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Songbook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.TokenCard

/-!
# The standard span harmonic comparison property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace Canvas

open Songbook Shape Filter Topology
variable {C : Canvas k} {i j l : Timed}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev Co (C : Canvas k) (i : Timed) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  FrameRep (C.Band i.obj) ι

abbrev Scorebook (C : Canvas k) := Songbook C.span

variable (U : C.Scorebook) (L : C.Card) (p : C.G.Z → H →L[ℂ] H)

abbrev Sections (ρ : C.Co i ι) := Piece U L.label ρ

/-- Invariant tensors. Coefficient action is inverted. -/
def Tones (ρ : C.Co i ι) :=
  knot (fun g => p (1,g)) (fun g => (ρ (C.pi i.obj g)).val)

/-- Inflation with no conjugation. -/
def Echoes (f : i ⟶ j) (ρ : C.Co j ι) (σ : C.Co i ι) : Prop :=
  ∀ g, σ g = ρ (C.send f.base.ok g)

/-- Pullback on coefficient harmonic sections, using the comparison gauge. -/
abbrev reverb {f : i ⟶ j} {ρ : C.Co j ι} {σ} (h : Echoes f ρ σ) :
    Sections U L ρ →ₗ[ℂ] Sections U L σ :=
  play (f := f) h
/-- **Harmonic comparison on the whole span.**
Includes all times (using the canonical linearization) and further deletion.
Topological isomorphisms in terms of convergence of sequences. -/
structure Audition where
  forms {i : Timed} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : C.Co i ι) :
    Sections U L ρ ≃ₗ[ℂ] Tones p ρ
  small {i : Timed} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : C.Co i ι} (x) :
    Lines.Small x ↔ Tendsto (fun n => (forms ρ (x n)).val) atTop (𝓝 0)
  via_rule {i : Timed} {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {ρ : C.Co i ι} {σ : C.Co i ν} {m} (h : ρ.Intertwines σ m) (x) :
    (forms σ (via h x)).val = mix m (forms ρ x).val
  pull_rule {i j : Timed} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : C.Co j ι} {σ}
    (f : i ⟶ j) (h : Echoes f ρ σ) (x) :
    (forms σ (reverb U L h x)).val = lines (p (f.tag,1)) (forms ρ x).val
variable {U L p}

omit [Points k] in
theorem echoes_iff {ρ : C.Co j ι} {σ} {f : i ⟶ j} :
    Echoes f ρ σ ↔ ∀ x, σ (C.pi i.obj x) = ρ (C.pi j.obj x) := by
  constructor
  · intro h x; rw [h, send_pi]
  · intro h g; obtain ⟨x,rfl⟩ := C.onto _ g; rw [send_pi, h]

omit [Points k] in
theorem Echoes.tones {ρ : C.Co j ι} {σ} {f : i ⟶ j} (h : Echoes f ρ σ) :
    Tones p σ = Tones p ρ := by simp only [Tones,echoes_iff.mp h]

namespace Audition
variable (a : Audition U L p)

theorem converges {ρ : C.Co i ι} (x y) :
    Lines.Converges x y ↔ Tendsto (fun n => (a.forms ρ (x n)).val) atTop (𝓝 (a.forms ρ y).val) := by
  rw [← tendsto_sub_nhds_zero_iff, Lines.Converges, a.small]
  simp_rw [map_sub]
  rfl

variable {ρ : C.Co j ι} {σ} {f : i ⟶ j} (h : Echoes f ρ σ)
  (e : ∀ v, p (f.tag,1) v = v)

include e
theorem reverb_forms x :
    (a.forms σ (reverb U L h x)).val = (a.forms ρ x).val := by
  rw [a.pull_rule]; exact PiLp.ext fun _ => e _
include a
theorem reverb_bijective : Function.Bijective (reverb U L h) := by
  constructor
  · intro x y eq
    exact (a.forms _).injective (Subtype.ext (by
      rw [← a.reverb_forms h e x, ← a.reverb_forms h e y, eq]))
  · intro y
    obtain ⟨x,hx⟩ := (a.forms ρ).surjective
      ⟨(a.forms σ y).val, by rw [← h.tones]; exact (a.forms σ y).property⟩
    exact ⟨x,(a.forms _).injective (Subtype.ext (by rw [a.reverb_forms h e,hx]))⟩

theorem reverb_small (x) :
    Lines.Small (fun n => reverb U L h (x n)) ↔ Lines.Small x := by
  rw [a.small, a.small]; simp_rw [a.reverb_forms h e]

end Audition
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

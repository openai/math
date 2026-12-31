module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.LeafPull

/-!
# Detecting continuity via harmonic sections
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


variable {A A' : OpenSubgroup C.K} {p : C.G.Z → H →L[ℂ] H}

variable [Fintype (Leaves A)] [DecidableEq (Leaves A)]
/-- The height space sees all compact types. -/
def Detects {K : Type} [Group K] [TopologicalSpace K] (u : K → H →L[ℂ] H) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : FrameRep K ι) (m : Matrix ι ι ℂ),
    (∀ x ∈ knot u (fun g => (ρ g).val), mix m x = 0) → m = 0

theorem Detects.reflect {K : Type} [Group K] [TopologicalSpace K] {u : K → H →L[ℂ] H}
    (d : Detects u) (ρ : FrameRep K ι) {X : Type} [TopologicalSpace X] (m : X → Matrix ι ι ℂ)
    (h : ∀ x ∈ knot u (fun g => (ρ g).val), Continuous fun t => mix (m t) x) :
    Continuous m := by
  let tr : Matrix ι ι ℂ →ₗ[ℂ] (knot u (fun g => (ρ g).val) → Col ι H) :=
    { toFun := fun n x => mix n x.val
      map_add' := fun _ _ => funext fun x => PiLp.ext fun _ => by
        simp [mix_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun x => PiLp.ext fun _ => by
        simp [mix_apply, mul_smul, Finset.smul_sum] }
  have e : IsClosedEmbedding tr := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.mpr fun n hn => d _ ρ n fun x hx => congrFun hn ⟨x,hx⟩)
  exact e.isEmbedding.continuous_iff.mpr (continuous_pi fun x => h x.val x.property)
structure Resounds (p : C.G.Z → H →L[ℂ] H) : Prop extends Phrasing p where
  detects : Detects (fun g => p (1,g))
  joint : Continuous (fun x : C.G.Z × H => p x.1 x.2)

omit [Points k] [Fintype ι] [DecidableEq ι] in
theorem Resounds.cont {X : Type} [TopologicalSpace X] (d : Resounds p)
    {z : X → C.G.Z} (hz : Continuous z) {v : X → Col ι H} (hv : Continuous v) :
    Continuous (fun t => lines (p (z t)) (v t)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    d.joint.comp (hz.prodMk ((PiLp.continuous_apply 2 _ i).comp hv)))

variable {a : C.Here A i} (U : C.Scorebook) (L : C.Card) (V : TimedVerse a ι)

/-- Strong continuity on harmonic sections. -/
def Strong : Prop :=
  ∀ x (t : ℕ → Time) y, Tendsto t atTop (𝓝 y) →
    Lines.Converges (fun n => runField U L V (t n) x) (runField U L V y x)
namespace Audition
variable {U L V} (D : Audition U L p) (d : Resounds p)
include D d

private theorem cont_flat (hi : Continuous (C.pi i.obj)) (h : Strong U L V) :
    Continuous (fun t => (adjust (i := i) V.flat t).val) := by
  let ρ := forgetTime (i := i) V.flat
  apply d.detects.reflect (ρ.comp ⟨C.pi i.obj, hi⟩)
  intro x hx
  obtain ⟨v,hv⟩ := (D.forms ρ).surjective ⟨x,hx⟩
  have hv' : (D.forms ρ v).val = x := congrArg Subtype.val hv
  rw [← hv']
  have c : Continuous (fun t => (D.forms ρ (timed (i := i) V.flat t U L v)).val) :=
    SeqContinuous.continuous (by intro _ _ ht; exact (D.converges ..).mp (h v _ _ ht))
  apply (d.cont (continuous_id.prodMk (continuous_const (y := (1 : C.K)))).inv c).congr
  intro t
  rw [D.time_formula,lines_mix]
  congr 1
  exact PiLp.ext fun _ => (d.mul (t,1) (t,1)⁻¹ _).symm.trans (by rw [mul_inv_cancel, d.one])

private theorem cont_beat (hi : Continuous (C.pi i.obj)) (h : Strong U L V) :
    Continuous (fun t => beat V (Disc.of t)) := by
  have c : Continuous (fun t => (beat V (Disc.of t⁻¹)).val) := continuous_matrix fun j k =>
    ((D.cont_flat d hi h).matrix_elem (baseLeaf A,j) (baseLeaf A,k)).congr fun t => by
      rw [adjust, SheetRep.flat_apply, ite_eq_left]
      · rfl
      · change a.sheets 1 (baseLeaf A) = _
        rw [map_one]
        rfl
  refine Units.continuous_iff.mpr ⟨(c.comp continuous_inv).congr ?_, c.congr ?_⟩
  · intro t; simp
  · intro t; rw [map_inv,map_inv]

omit D d [DecidableEq ι] in
private theorem cont_mix {m : Time → Matrix ι ι ℂ} {x : Time → Col ι H}
    (hm : Continuous m) (hx : Continuous x) :
    Continuous (fun t => mix (m t) (x t)) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => (hm.matrix_elem i j).smul
      ((PiLp.continuous_apply 2 _ j).comp hx))
/-- On standard stages, continuity of the coefficient action iff strong
continuity on harmonic sections. -/
theorem continuity [CompleteSpace H] {S : Cof} (hi : i.obj = right S) :
    Continuous (fun t => beat V (Disc.of t)) ↔ Strong U L V := by
  refine ⟨fun h x t y ht => ?_, D.cont_beat d (by rw [hi]; exact (C.proj S).continuous)⟩
  rw [D.fieldConverges d.toPhrasing]
  simp_rw [D.timeField]
  exact ((cont_mix (Units.continuous_val.comp (h.comp continuous_inv))
    (d.cont (continuous_id.prodMk continuous_const) continuous_const)).tendsto _).comp ht

end Audition
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

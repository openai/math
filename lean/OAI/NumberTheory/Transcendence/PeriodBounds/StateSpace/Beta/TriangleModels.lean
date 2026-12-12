module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.ClosedModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.MeshTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.IntegralBounds

/-!
# Closed realizations: triangle surfaces

Immediate from the CoverCosts tower and charge identification: descend
both fields to a common compact surface; trials are constant sequences.
See also `Tall.shines` in `PeriodBounds.SurfaceEnergy.CoverCosts.SubmeanTransfer` (same strategy and
similar invocations `hold`, `read` there).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

open MeshCosts CoverCosts MetricMesh

universe u v

variable [T2Space S] (hp : Reg p)
  {ι : Type} [Finite ι] (M : Mesh ι) (g : Cloth ι) (q : ι → ℂ → S) (ℓ : ι → ℂ → T)
  (hM : M.Closed) (hg : g.Smooth)
  (hq : M.Presents q) (hℓ : Lifts q p ℓ)

lemma tall_reel [Buoy.{u}] [Tablet.{u}] [Sealed.{u,u}]
    {s : SetUp} {r : T → s.C}
    {M' : Mesh (ι × Fin s.d)} {t : ι × Fin s.d → ℂ → s.C}
    {N : Subgroup (deck p)}
    (h : Tall M g ℓ N s.d r M' t)
    {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
    {f : T → X} {F : s.C → X} (eq : ∀ x, F (r x) = f x) :
    Reel (stage hp M g q ℓ hM hg hq hℓ) N s f (fun _ => F) := by
  intro ρ cue B hb hi
  obtain ⟨_,hl⟩ := cue.span
  have hold := Buoy.hold h.realizes (h.lip cue.eqv eq hl)
  obtain ⟨nt, read⟩ := h.charge cue.eqv eq hl hb hi
  have hd : 0 < (s.d : ℝ) := by exact_mod_cast h.pos
  have c : (stage hp M g q ℓ hM hg hq hℓ).J B f = (cost F).toReal / s.d :=
    (eq_div_iff hd.ne').mpr ((mul_comm ..).trans read.symm)
  rw [c]
  refine ⟨fun _ => hold, by positivity, ?_⟩
  rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal nt]
  exact tendsto_const_nhds

public lemma stage_shared [Turret] [Buoy.{u}] [Tablet.{u}] [Sealed.{u,u}]
    [Buoy.{v}] [Tablet.{v}] [Sealed.{v,v}] :
    Shared.{u,v} (stage hp M g q ℓ hM hg hq hℓ) := by
  intro N _
  obtain ⟨d,D,_,_,_,_,_,_,_,h⟩ := Turret.choose hq hM hg hp hℓ N
  let s : SetUp := {C := D, d}
  intro X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ _ _ _ hf hg'
  obtain ⟨F,hF⟩ := h.descend hf.kernel hf.eqv
  obtain ⟨G,hG⟩ := h.descend hg'.kernel hg'.eqv
  refine ⟨s, fun _ => F, fun _ => G, ?_, ?_, ?_⟩
  · apply tall_reel; exact h; exact hF
  · apply tall_reel; exact h; exact hG
  · intro Z _ _ _ _ _ _ _ i _ _
    exact tall_reel hp M g q ℓ hM hg hq hℓ h fun x => congrArg₂ i (hF x) (hG x)

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo

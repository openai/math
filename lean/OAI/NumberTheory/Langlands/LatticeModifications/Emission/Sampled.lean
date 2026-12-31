module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Gamma
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Packets sampled by daylots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply _root_.CategoryTheory DG Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

open Lab

variable {σ : Type} [Finite σ] {L : Daylot σ}

omit [Serre.Available] in
lemma daylot_enters (k : L.Ok F n) (full : ∀ i : F, ∃ a, 0 < L.ray a i) :
    (L.stencil F).route.Enters (orthant σ) F.cone := by
  let := Fintype.ofFinite σ
  apply Route.Enters.of_maps
  intro z hz
  change ∀ i, 0 < im _ i
  intro i
  rw [Stencil.im_route, rx, Euler.columns_apply, Finset.sum_apply]
  simp only [Stencil.mat_axis]
  refine Finset.sum_pos' (fun a _ => ?_) ?_
  · exact mul_nonneg (hz a).le (Rat.cast_nonneg.mpr ((k.sun a).nonneg i))
  · obtain ⟨a,b⟩ := full i
    exact ⟨a, Finset.mem_univ _, mul_pos (hz a) (Rat.cast_pos.mpr b)⟩

namespace PairYears

omit [Serre.Available] [Finite σ] in
lemma Both.ready (c : P.Both U bt n F m) (k : L.Ok F n) (z : P.yr.Floatwheel bt m L) :
    z.Ready U F ↔ Years.Floatwheel.Ready (x := P.wide) (p := bt) z U F :=
  ⟨fun r => .of_ready c.wide.choose_spec k (fun a => (r.deploy a).toReady) r.disj,
   fun r => .of_ready c.yr.choose_spec k (fun a => (r.deploy a).toReady) r.disj⟩

lemma Both.sampled [Forge.DialLaw] (c : P.Both U bt n F m)
    (k : L.Ok F n) (full : ∀ i : F, ∃ a, 0 < L.ray a i)
    {z : P.yr.Floatwheel bt m L} (r : z.Ready U F) (t : Line ℚ L.degree) :
    P.Sampled U F m (z.ruler.sheet t) := by
  let := Fintype.ofFinite σ
  have e := daylot_enters k full
  let p : σ → ℂ := fun _ => Complex.I
  have hp : p ∈ (orthant σ).tube := by rw [orthant_tube]; simp [p]
  exact ⟨σ, inferInstance, _, _, _,
    ((c.ready k z).mp r).calibrated c.wide.choose_spec, r.calibrated c.yr.choose_spec,
    e, ⟨_, hp, e.maps hp⟩, t, rfl⟩

end PairYears

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

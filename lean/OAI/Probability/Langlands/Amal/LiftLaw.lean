module

public import OAI.Probability.Langlands.Amal.Grade
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.UFrame.Moves

/-!
# Compactness of environment laws
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter
open scoped Topology

variable [Serre.Available.{0}]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]

namespace LiftLaw

variable {E I : Type} [Monoid E] (W : World A) (U : UFrame I)
local notation "P" => U.ranked (fun _ => W.B)

@[instance_reducible] def world : World A where
  B := (P).cat
  j := W.j.seq (U.rankedDiagT W.B)
  scales := W.scales.seq_one (U.rankedDiag_scales W.B)

theorem world_map {X Y : A} (f : Mor X Y) :
    (world W U).j.map f =
      (P).map ((world W U).j X) ((world W U).j Y) (fun _ => W.j.map f) := rfl

variable (T : I → Env E W.B) (h : ∀ i, (T i).mass = 1)
include h

@[instance_reducible] def obj : (world W U).B :=
  (P).obj (fun i => (T i).obj) ⟨1, Eventually.of_forall fun i => (h i).le⟩

@[instance_reducible] def lift : Env E (world W U).B where
  obj := obj W U T h
  act e := (P).map _ _ (fun i => (T i).act e)
  one := by rw [← (P).map_aid]; exact (P).map_congr _ _ fun i => (T i).one
  mul e d := by rw [← (P).map_seq]; exact (P).map_congr _ _ fun i => (T i).mul e d

theorem lift_act (e : E) :
    (lift W U T h).act e =
    (P).map (obj W U T h) (obj W U T h) (fun i => (T i).act e) := rfl

theorem lift_mass : (lift W U T h).mass = 1 :=
  tendsto_nhds_unique (U.ranked_transfers _ (obj W U T h))
    (tendsto_const_nhds.congr fun i => (h i).symm)

theorem lift_eval {X Y : A} (f : Arr E X Y) :
    (lift W U T h).eval (world W U).j f =
    (P).map (obj W U T h ⊗ₒ (world W U).j X) (obj W U T h ⊗ₒ (world W U).j Y)
      (fun i => (T i).eval W.j f) := by
  induction f using Alg.ind with
  | atom =>
    rw [Env.eval_atom, lift_act, world_map]
    erw [← (P).map_tensor]
    exact (P).map_congr _ _ fun i => ((T i).eval_atom W.j _ _).symm
  | add f g hf hg =>
    rw [Env.eval_add, hf, hg, ← ULPlan.map_add]
    exact (P).map_congr _ _ fun i => ((T i).eval_add W.j _ _).symm

theorem tends (t : Test E A) :
    Tendsto (fun i => obs t ((T i).law W)) U.f
      (𝓝 (obs t ((lift W U T h).law (world W U)))) := by
  simp_rw [Env.obs_law _ _ (lift_mass W U T h), Env.obs_law _ _ (h _)]
  unfold Env.rk; rw [lift_eval]
  exact (U.ranked_transfers _).rk _ _ _

end LiftLaw

open LiftLaw

public theorem lift_laws {Λ κ : Type} (W : World A) : LiftLaws (Λ := Λ) (κ := κ) W := by
  intro z hz
  let R := {x | ∃ T : Env (Slots Λ κ) W.B, T.mass = 1 ∧ T.law W = x}
  choose T hn hx using fun i : R =>
    (show ∃ T : Env (Slots Λ κ) W.B, T.mass = 1 ∧ T.law W = i.val from i.property)
  have : (comap (Subtype.val : R → _) (𝓝 z)).NeBot := mem_closure_iff_comap_neBot.mp hz
  let U : UFrame R := ⟨Ultrafilter.of (comap Subtype.val (𝓝 z))⟩
  have hu : Tendsto (fun i => (T i).law W) U.f (𝓝 z) := by
    simp_rw [hx]
    exact tendsto_comap.mono_left (Ultrafilter.of_le _)
  refine ⟨world W U, lift W U T hn, lift_mass W U T hn, cube_ext (fun t => ?_)⟩
  exact tendsto_nhds_unique (tends W U T hn t) (((continuous_obs t).tendsto z).comp hu)

end OAI.Probability.Langlands.Amal

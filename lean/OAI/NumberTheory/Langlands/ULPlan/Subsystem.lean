module

public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
public import OAI.NumberTheory.Langlands.TensorStrict
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.FlattenEquiv
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# Changing admissibility in a measured ultralimit

Restricting objects to an admissible subclass still realizing each old
family up to eventual equality yields an equivalent limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) (Q : ULPlan U C)

/-- A subsystem still realizing the same families up to eventual equality. -/
structure Subsystem : Prop where
  weight : ∀ i, Q.weight i = P.weight i
  incl : ∀ x, P.ok x → Q.ok x
  enough : ∀ y, Q.ok y → ∃ x, P.ok x ∧ ∀ᶠ i in U.f, x i = y i

namespace Subsystem

variable {P Q} (h : P.Subsystem Q)
include h

theorem pass : P.Pass Q P.eval :=
  P.pass_reindex (.id U) Q h.weight h.incl

variable [Serre.Available.{max u v}]

@[instance_reducible]
def iota : AF P.cat Q.cat :=
  P.send Q P.eval h.pass

theorem rep_iota (X : P.cat) : (h.iota X).rep = X.rep := rfl

theorem iota_map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    h.iota.map (P.map X Y f) = Q.map (h.iota X) (h.iota Y) f :=
  P.send_eval_map id Q h.pass X Y f

theorem iota_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    h.iota.sub (P.sub X s) = Q.sub (h.iota X) s :=
  P.send_eval_sub id Q h.pass X s

theorem elen_iota (X : P.cat) :
    elen Q.cat (h.iota X) = elen P.cat X :=
  P.elen_send ..

theorem iota_equiv : h.iota.IsEquiv := by
  have ff : h.iota.Faithful := P.send_faithful ..
  refine ⟨ff.full_of_sub_surjective ?_, ff, ?_⟩
  · intro X t
    obtain ⟨s,rfl⟩ := Q.sub_surjective _ t
    exact ⟨_, h.iota_sub X s⟩
  · intro Y
    obtain ⟨x,hx,e⟩ := h.enough Y.rep (Q.ok_rep Y)
    refine ⟨P.obj x hx, Q.iso_of_eventually _ _ ?_⟩
    filter_upwards [e] with i hi
    exact ⟨IsoA.ofEq hi⟩

section

variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [Q.full.MulClosed] [Q.Monoidal]

/-- If closed under tensor and tensor descends for Q, then also for P. -/
theorem monoidal : P.Monoidal := by
  constructor
  intro X Y Z s w
  rw [← P.quo.map_isIso_iff] at w ⊢
  apply h.iota_equiv.faithful.of_map_isIso
  have t := h.iota.map_isIso w
  change (h.iota.map (P.q.map s)).IsIso at t
  change (h.iota.map (P.q.map (X ◁ₐ s))).IsIso
  rw [← P.map_eval, h.iota_map] at t ⊢
  change (Q.map (h.iota (P.q X) ⊗ₒ h.iota (P.q Y)) (h.iota (P.q X) ⊗ₒ h.iota (P.q Z))
    (fun i => (h.iota (P.q X)).rep i ◁ₐ (P.eval i).map s)).IsIso
  rw [Q.map_whiskerLeft]
  exact (tLeft (h.iota (P.q X))).map_isIso t

theorem iota_semTensor [P.Monoidal] :
    ∃ F : STFun P.cat Q.cat, F.toAF = h.iota ∧ F.Strict :=
  ⟨P.sendST Q P.evalST h.pass, rfl, fun _ _ => IsoA.isRefl_refl _⟩

end

variable [∀ i, Tensor (C i)]
variable [P.full.MulClosed] [Q.full.MulClosed] [P.full.UnitClosed] [Q.full.UnitClosed]
variable [P.Monoidal] [Q.Monoidal]

theorem iota_tensor :
    ∃ F : TFun P.cat Q.cat, F.toAF = h.iota ∧ F.Strict :=
  ⟨P.sendT Q P.evalT h.pass, rfl,
    ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩⟩

end Subsystem

end OAI.NumberTheory.Langlands.ULPlan

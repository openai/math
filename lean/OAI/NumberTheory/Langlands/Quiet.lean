module

public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.Stored.Center
public import OAI.NumberTheory.Langlands.Store.Pi
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AF.AFPair

/-!
# Passive systems

If active arrows respect all cylinders on the opposite leg, give trivial storage;
all active arrows may become passive simultaneously.

Also gives the graph-as-range formula useful for establishing such compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
universe u

/-- No storage. -/
def Store.none : Store.{u} := Store.pi (ι := Empty) Empty.elim

instance : Subsingleton Store.none.Region := ⟨fun _ _ => funext fun i => i.elim⟩
instance : Subsingleton Store.none.Move := ⟨fun _ _ => funext fun i => i.elim⟩

instance : DirectedStore Store.none :=
  @Store.instDirectedStorePi Empty Empty.elim (fun i => i.elim)

namespace TensorPP

variable {N C : Ac.{u}} [Tensor N] [Abel C] {F : AF N C}
    (T : TensorPP F.pp.toRawPP)

/-- Active arrows respect cylinders on the opposite leg. -/
def Quiet : Prop :=
  ∀ ⦃X Y Y'⦄ (p : Sb (F X)) (g : Mor (F Y) (F Y')),
    (T.active.wl X g).push (T.cylSb Y p) ≤ T.cylSb Y' p

/-- Trivial storage. -/
def silent (h : T.Quiet) (S : Store) : T.Controller S where
  run _ := .id _
  one _ := rfl
  mul _ _ _ _ := rfl
  compat _ _ _ _ := rfl
  tiny _ := ⟨⊥, S.tiny_bot, fun _ => rfl⟩
  disjoint _ _ _ _ _ _ := h _ _
  inner _ _ _ := by
    refine ⟨IsoA.refl _, fun _ => rfl, fun p => ?_⟩
    rw [IsoA.refl_hom, Active.wl_aid, Mor.aid_push]
    rfl

variable {T} (h : T.Quiet)

/-- For saturation by all arrows via `Stored.center`. -/
abbrev Quiet.stored : Stored Store.none.{0} T.active :=
  (T.silent h _).stored

theorem Quiet.out_full : h.stored.out.Full :=
  fun _ _ f => ⟨h.stored.centerMk f (fun {m n} _ => by rw [Subsingleton.elim m n]), rfl⟩

include h in
theorem Quiet.commute {X X' Y Y'} (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    T.active.Commute f g := by
  have hf : h.stored.Supports ⊥ f := fun {m n} _ => by rw [Subsingleton.elim m n]
  exact hf.commute_all g

end TensorPP

theorem AF.graphSb_eq_range {N C : Ac} [Abel C] (F : AF N C) {X Y : N}
    (a : Mor (F X) (F Y)) :
    F.graphSb a = (F.map bip.inl + a ≫ₐ F.map bip.inr).range := by
  apply Sb.ext
  rw [F.forall_pair]
  intro x y
  rw [AF.pair_mem_graphSb, Mor.mem_range]
  simp only [Mor.add_apply, Mor.seq_apply]
  change _ ↔ ∃ z, F.pair z (a z) = F.pair x y
  simp

end OAI.NumberTheory.Langlands

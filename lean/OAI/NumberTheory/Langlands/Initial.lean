module

public import OAI.NumberTheory.Langlands.ModelA.FreeModel
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Pi.Basic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Initial PP system

It can be concretely modeled by a product of finitely presented functors.
Thus universal inclusions admit witnesses by an explicit matrix equation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {X Y : C}

namespace Cospan

/-- There is a matrix witness for the universal inclusion. -/
def Implies (p q : Cospan X) : Prop :=
  ∃ (u : Mor (bip X p.Z) q.Z) (v : Mor p.Y q.Y),
    p.matrix ≫ₐ v = (fst ≫ₐ q.f) - (u ≫ₐ q.g)

theorem Implies.eval_le {p q : Cospan X} (h : p.Implies q) (S : PP C) :
    p.eval S ≤ q.eval S := by
  obtain ⟨u,v,h⟩ := h
  let M := S.model
  rw [M.le_iff]
  intro x
  rw [M.mem_eval_iff, M.mem_eval]
  rintro ⟨z,hz⟩
  have h' := congrArg (fun a => M.act a (M.pair x z)) h.symm
  simp only [pp_chase, hz] at h'
  exact ⟨_, (sub_eq_zero.mp h').symm⟩

end Cospan

namespace PresentedProduct

private abbrev Carrier (X : C) :=
  ∀ p : (Σ U : C, Cospan U), Mor (bip p.1 p.2.Z) X


private def rel (X : C) : AddSubgroup (Carrier X) where
  carrier := {x | ∀ p, ∃ v, p.2.matrix ≫ₐ v = x p}
  zero_mem' _ := ⟨_, Mor.seq_zero ..⟩
  add_mem' := by
    intro x y hx hy p
    obtain ⟨a,ha⟩ := hx p
    obtain ⟨b,hb⟩ := hy p
    exact ⟨a + b, by rw [Mor.seq_add, ha, hb]; rfl⟩
  neg_mem' := by
    intro x hx p
    obtain ⟨a,ha⟩ := hx p
    exact ⟨-a, by rw [Mor.seq_neg, ha]; rfl⟩

private def point (f : Mor X Y) : Carrier X →+ Carrier Y where
  toFun x p := x p ≫ₐ f
  map_zero' := funext fun _ => Mor.zero_seq ..
  map_add' _ _ := funext fun _ => Mor.add_seq ..

private def modl (C : Ac) : ModelA C where
  El X := Carrier X ⧸ rel X
  act f := QuotientAddGroup.map _ _ (point f) (by
    intro x hx p
    obtain ⟨a,ha⟩ := hx p
    exact ⟨_, (Mor.seq_assoc _ a _).symm.trans (congrArg (· ≫ₐ f) ha)⟩)
  act_aid x := QuotientAddGroup.induction_on x fun _ =>
    congrArg (QuotientAddGroup.mk' _) (funext fun _ => Mor.seq_aid ..)
  act_seq _ _ x := QuotientAddGroup.induction_on x fun _ =>
    congrArg (QuotientAddGroup.mk' _) (funext fun _ => (Mor.seq_assoc ..).symm)
  act_add _ _ x := QuotientAddGroup.induction_on x fun _ =>
    congrArg (QuotientAddGroup.mk' _) (funext fun _ => Mor.seq_add ..)


private def mk : Carrier X →+ (modl C).freeModel.El X :=
  QuotientAddGroup.mk' _

private theorem act_eq (f : Mor X Y) (x : Carrier X) :
    (modl C).freeModel.act f (mk x) = mk (fun i => x i ≫ₐ f) := rfl

private theorem eq_iff (x y : Carrier X) :
    mk x = mk y ↔ ∀ i, ∃ v, i.2.matrix ≫ₐ v = x i - y i := by
  rw [← sub_eq_zero, ← map_sub]
  exact QuotientAddGroup.eq_zero_iff _

private theorem witness (p q : Cospan X)
    (h : p.eval (modl C).freePP ≤ q.eval (modl C).freePP) : p.Implies q := by
  classical
  let i : Σ U : C, Cospan U := ⟨X, p⟩
  let x : Carrier X := Pi.single i fst
  let z : Carrier p.Z := Pi.single i (-snd)
  rw [(modl C).freeModel.le_iff] at h
  specialize h (mk x)
  rw [RawPP.Model.mem_eval, RawPP.Model.mem_eval] at h
  have hx : (modl C).freeModel.act p.f (mk x) = (modl C).freeModel.act p.g (mk z) := by
    rw [act_eq, act_eq, eq_iff]
    intro j
    by_cases he : j = i
    · subst j
      exact ⟨aid _, by simp [x,z]; rfl⟩
    · exact ⟨0, by simp [x,z,he]⟩
  obtain ⟨u,hu⟩ := h ⟨_,hx.symm⟩
  have hs : Function.Surjective (mk (X := q.Z)) := QuotientAddGroup.mk'_surjective _
  obtain ⟨u',rfl⟩ := hs u
  rw [eq_comm, act_eq, act_eq, eq_iff] at hu

  obtain ⟨v,hv⟩ := hu i
  exact ⟨u' i, v, by simpa only [x, Pi.single_eq_same] using hv⟩

end PresentedProduct

namespace PP

/-- Initial PP system: all predicates presented, all inclusions formally witnessed. -/
structure Initial (S : PP C) : Prop where
  free : S.Free
  witness {X : C} (p q : Cospan X) : p.eval S ≤ q.eval S → p.Implies q

theorem Initial.transfers {S : PP C} (h : S.Initial) (T : PP C) :
    S.Transfers T :=
  fun p q e => (h.witness p q e).eval_le T

theorem Initial.nonempty_hom {S : PP C} (h : S.Initial) (T : PP C) :
    Nonempty (S.Hom T) :=
  (RawPP.Free.nonempty_hom_iff h.free).mpr (h.transfers T)

open PresentedProduct in
theorem exists_initial (C : Ac) : ∃ S : PP C, S.Initial :=
  ⟨(modl C).freePP, (modl C).freePP_free, witness⟩

end PP

end OAI.NumberTheory.Langlands

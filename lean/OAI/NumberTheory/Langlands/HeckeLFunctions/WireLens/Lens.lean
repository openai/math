module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActTransport
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Scope for an abstract wire system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open scoped Ac
open WireSys

variable {C : Ac.{0}} [Tensor C]

structure WireLens (R : WireSys C) where
  S : Scope C
  out : S.sys.Emb R
  full : out.Surjective

theorem WireLens.exists [HasWireRealizations.{0}] (R : WireSys C) [R.Independent] :
    Nonempty (WireLens R) := by
  obtain ⟨D,ab,t,m,tm,F,e,_,he⟩ := R.exists_wire_realization
  exact ⟨⟨{ D, F }, e.inv he, e.inv_surjective _⟩⟩

namespace WireLens
variable {R : WireSys C} (L : WireLens R) {X Y : C}

abbrev incl := L.out.inv L.full
abbrev graph (f : L.S.A X Y) := L.out (L.S.graph f)

theorem round (p : R.pred X) : L.out (L.incl p) = p := L.out.app_inv _ _
theorem back (p : L.S.Cut X) : L.incl (L.out p) = p := L.out.inv_app _ _

theorem top : L.out.range = ⊤ := Emb.surjective_iff.mp L.full

theorem attained [R.Attained] : L.S.sys.Attained := by
  apply L.out.attained
  rw [L.top]
  exact fun _ _ _ => trivial

abbrev shift (S : Scope C) (e : R.Emb S.sys) : L.S.Shift S :=
  ⟨e.comp L.out⟩

theorem shift_graph (S : Scope C) (e : R.Emb S.sys) (f : L.S.A X Y) :
    e (L.graph f) = S.graph ((L.shift S e).arr f) :=
  (L.shift S e).graph f

variable {G : Type} [Monoid G] (a : R.RightAct G)

lemma stable : a.Stable L.out.range := by
  rw [L.top]; exact fun _ _ _ _ => trivial

abbrev action := a.along L.out (L.stable a)

theorem act (g) (p : L.S.Cut X) :
    L.out ((L.action a).act g p) = a.act g (L.out p) :=
  a.app_along ..

abbrev tr (g : G) : L.S.Shift L.S := ⟨(L.action a).act g⟩

theorem act_graph (g) (f : L.S.A X Y) :
    a.act g (L.graph f) = L.graph ((L.tr a g).arr f) := by
  unfold graph
  rw [← L.act, ← Scope.Shift.graph]

theorem cont [TopologicalSpace G] (ha : a.IsContinuous) :
    (L.action a).IsContinuous := ha.along _ _

end WireLens

end OAI.NumberTheory.Langlands.HeckeLFunctions

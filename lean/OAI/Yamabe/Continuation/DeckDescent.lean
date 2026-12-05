module

public import OAI.Yamabe.Cohomology.AlexanderSpanier
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Metrizable.Basic
import OAI.Yamabe.Cohomology.CochainSheaf

namespace OAI

/-!
# Cochain descent along deck quotients
-/

public section

open Set Function TopologicalSpace
open Yamabe.Cohomology.AlexanderSpanier

namespace Yamabe.Continuation.RationalCohomology.Orbit

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

theorem descends (D : Type) [Group D] (p : C(E,B)) [MulAction D E]
    [ContinuousConstSMul D E] [MetrizableSpace B]
    (hp : IsLocalHomeomorph p) (hs : Surjective p)
    (hr : ∀ x y, p x = p y ↔ ∃ g : D, g • y = x)
    (c : cochainComplex E) (hc : ∀ g : D, cochainComplex.pull ⟨(g • ·), continuous_const_smul g⟩ c = c) :
    ∃ b : cochainComplex B, cochainComplex.pull p b = c := by
  have loc (y : B) : ∃ U, IsOpen U ∧ y ∈ U ∧
      ∃ b, ∀ z, p z ∈ U → GermEq z (cochainComplex.pull p b) c := by
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨V,ov,xv,iv⟩ := hp.isLocallyInjective x
    let i : C(V,E) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨b,hb⟩ := cochainComplex.pull_surjective (p.comp i)
      (injOn_iff_injective.mp iv) (cochainComplex.pull i c)
    rw [cochainComplex.pull_comp] at hb
    refine ⟨_, hp.isOpenMap V ov, mem_image_of_mem _ xv, b, ?_⟩
    rintro z ⟨t,tv,e⟩
    obtain ⟨g,rfl⟩ := (hr _ _).mp e
    let s : C(E,E) := ⟨_, continuous_const_smul g⟩
    have h : GermEq (s z) (cochainComplex.pull p b) c :=
      (cochainComplex.pull_eq ov.isOpenMap_subtype_val).mp hb ⟨_,tv⟩
    have k := h.pull
    have e : p.comp s = p := ContinuousMap.ext fun _ => (hr _ _).mpr ⟨g, rfl⟩
    rwa [← cochainComplex.pull_comp, e, hc g] at k
  choose U hU using loc
  choose b hb using fun y => (hU y).2.2
  obtain ⟨a,ha⟩ := cochainComplex.patch U (fun y => (hU y).1) b (by
    intro i j y yi yj
    obtain ⟨x, rfl⟩ := hs y
    exact (GermEq.pull_iff hp.isOpenMap x).mp ((hb i x yi).trans (hb j x yj).symm))
  refine ⟨a, GermEq.ext fun x => ?_⟩
  have hx := (hU (p x)).2.1
  exact (ha _ _ hx).pull.trans (hb _ _ hx)

end Yamabe.Continuation.RationalCohomology.Orbit

end
end OAI

namespace OAI

/-!
# Cochain descent along deck quotients
-/

public section

open Function TopologicalSpace
open Yamabe.Cohomology.AlexanderSpanier

namespace Yamabe.Continuation.RationalCohomology.Orbit

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

theorem pull_injective (p : C(E,B)) (hp : IsLocalHomeomorph p) (hs : Surjective p) :
    Injective (cochainComplex.pull p) := by
  intro a b e
  apply GermEq.ext
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact (cochainComplex.pull_eq hp.isOpenMap).mp e x

end Yamabe.Continuation.RationalCohomology.Orbit

end

end OAI

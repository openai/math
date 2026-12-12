module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Flabby
public import OAI.NumberTheory.Transcendence.Geo.Betti.Subdivision
public import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-!
# Local acyclicity for test cochains

Subject to the local contraction condition, the complex of germs
of test cochains is
quasi-isomorphic to the coefficient group. If also metrizable,
and restrictions along rational affine maps are allowed, we obtain
a flabby resolution, and a quasi-isomorphism taking test cochains
to its global sections.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Betti

variable {A : Type} [AddCommGroup A] {i : ℤ}

theorem augMap_constClass (Z : Type) [TopologicalSpace Z] (a : A) :
    (SS.augMap A (sing Z)).H 0 ((Cx.single.HEquiv 0 A).symm a) = constClass Z a := by
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _)]
  rfl

theorem contractible_augMap (Z : Type) [TopologicalSpace Z] [ContractibleSpace Z] :
    (SS.augMap A (sing Z)).Qiso := by
  intro i
  by_cases hi : i = 0
  · subst i
    apply ((Cx.single.HEquiv 0 A).symm.bijective.of_comp_iff _).mp
    rw [show _ ∘ _ = _ from funext (augMap_constClass (A := A) Z)]
    exact constClass_bijective
  · let := Cx.single.subsingleton (A := A) hi
    have : Subsingleton ((Cx.single 0 A).H i) :=
      Cx.exact_iff.mpr fun a _ => Subsingleton.elim 0 a ▸ Cx.bdry_zero
    let := cohom_subsingleton_contractible (A := A) (X := Z) hi
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, this.elim _ _⟩⟩

namespace Test

variable {X Y Z : Test} {V U : Set X}

abbrev augHom (X : Test) (A : Type) [AddCommGroup A] := SS.augMap A X.K

theorem H_pull_aug (f : X ⟶ Y) (a : (Cx.single 0 A).H i) :
    (pull A f).H i ((Y.augHom A).H i a) = (X.augHom A).H i a :=
  congrArg (fun g => g a) (Cx.Hom.comp_H (pull A f) _ i).symm

abbrev terminalHom (X : Test) : X ⟶ all Unit :=
  homOfOK (.const _ ()) (fun _ _ => ok_all _)

abbrev Has.hom {x : X} (hx : X.Has x) : all Unit ⟶ X :=
  homOfOK (.const _ x) (fun n _ => hx.ok_const n)

theorem Has.sub {x : U} (hx : X.Has x) : (X.sub U).Has x :=
  (ok_sub _).mpr hx

theorem Has.H_aug_injective {x : X} (hx : X.Has x) :
    Function.Injective ((X.augHom A).H i) := by
  intro a b e
  apply (contractible_augMap Unit i).1
  rw [← H_pull_aug hx.hom, ← H_pull_aug hx.hom b, e]

theorem Contracts.pull_in_image (h : X.Contracts V U)
    (a : ((X.sub U).cochain A).H i) :
    ∃ b, ((X.sub V).augHom A).H i b = (pull A (inclusion h.1)).H i a := by
  obtain ⟨-, y, F, hy, h₀, h₁, hp⟩ := h
  rw [hp.pull_H (inclusion _) (terminalHom _ ≫ hy.sub.hom)
    (fun x => Subtype.ext (h₀ x)) h₁, pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  obtain ⟨b, hb⟩ := (contractible_augMap Unit i).2 ((pull A hy.sub.hom).H i a)
  exact ⟨b, by rw [← hb]; exact (H_pull_aug _ b).symm⟩

/-! ### Stalk cohomology -/

variable {x : X}

theorem H_stalk_repr (a : ((X.sheaf A).stalk x).H i) :
    ∃ (W : Opens X) (hx : x ∈ W), ∃ b, (germAt hx).H i b = a := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj a
  obtain ⟨d, rfl⟩ := surjective_germ c
  obtain ⟨W, hx, hd⟩ := germ_zero.mp (((X.germ x).comm rfl d).symm.trans hc)
  have hz : ((X.sub W).cochain A).Cycle ((res W).f i d) :=
    ((res (X := X) (U := W) (A := A)).comm rfl d).trans hd
  exact ⟨W, hx, Cx.cl _ ((res W).f i d), by rw [Cx.Hom.H_cl _ hz, germAt_res_apply]⟩

theorem H_germ_zero (a : (X.cochain A).H i) (h : (X.germ x).H i a = 0) :
    ∃ W : Opens X, x ∈ W ∧ (res W).H i a = 0 := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, Cx.cl_eq_zero (hc.map _)] at h
  obtain ⟨s, hs⟩ := h
  obtain ⟨d, rfl⟩ := surjective_germ s
  obtain ⟨W, hx, hd⟩ := germ_eq.mp (((X.germ x).comm (sub_add_cancel i 1) d).symm.trans hs)
  exact ⟨W, hx, by
    rw [Cx.Hom.H_cl _ hc, Cx.cl_eq_zero (hc.map _)]
    exact ⟨_, ((res W).comm _ d).trans hd⟩⟩

theorem Local.qiso_sheafAug (h : X.Local) :
    (X.sheafAug A).Qiso := by
  intro x i
  rw [sheafAug_app, Cx.Hom.comp_H]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨W, hx, hw⟩ := H_germ_zero _ ha
    obtain ⟨-, -, -, -, y, -, hy, _⟩ := h x W W.isOpen hx
    exact hy.sub.H_aug_injective (by rw [← H_pull_aug (X.val W) a, map_zero]; exact hw)
  · intro a
    obtain ⟨W, hx, b, rfl⟩ := H_stalk_repr a
    obtain ⟨V, hv, hxv, hc⟩ := h x W W.isOpen hx
    let U : Opens X := ⟨V, hv⟩
    change X.Contracts U W at hc
    obtain ⟨z, hz⟩ := hc.pull_in_image b
    refine ⟨z, ?_⟩
    erw [AddMonoidHom.comp_apply, ← germAt_res (U := U) hxv, Cx.Hom.comp_H,
      AddMonoidHom.comp_apply, H_pull_aug (X.val U), hz,
      ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, germAt_inclusion]

theorem toGlobal_zero {c : (X.cochain A).E i} :
    (X.toGlobal A).f i c = 0 ↔ LocallyZero c := by
  constructor
  · intro e x
    obtain ⟨W, hw⟩ := (germ_zero (x := x) (c := c)).mp (by rw [← eval_toGlobal, e, map_zero])
    exact ⟨W, W.isOpen, hw⟩
  · intro h
    refine CxSh.section_ext fun x _ => ?_
    obtain ⟨W, ho, hw⟩ := h x
    rw [map_zero]
    exact germ_zero.mpr ⟨⟨W, ho⟩, hw⟩

theorem Subdivides.qiso_toGlobal [MetrizableSpace X] (h : X.Subdivides) :
    (X.toGlobal A).Qiso :=
  h.qiso _ (fun _ => surjective_toGlobal) (fun _ _ => toGlobal_zero)

theorem Good.qiso_toGlobal (h : X.Good) :
    (X.toGlobal A).Qiso :=
  letI := h.metrizable
  h.subdivides.qiso_toGlobal

theorem local_all_iff {Z : Type} [TopologicalSpace Z] :
    (all Z).Local ↔ LocallyContractibleSpace Z := by
  constructor
  · intro h x U hx
    obtain ⟨V, hv, hxv, hvu, y, F, -, h₀, h₁, _⟩ :=
      h x (interior U) isOpen_interior (mem_interior_iff_mem_nhds.mpr hx)
    let g : C(interior U, U) := .inclusion interior_subset
    exact ⟨V, hvu.trans interior_subset, hv.mem_nhds hxv, g y,
      ⟨⟨g.comp F, fun z => Subtype.ext (h₀ z), fun z => congrArg g (h₁ z)⟩⟩⟩
  · intro h
    apply local_all
    intro x U hu hx
    obtain ⟨V, hv, hxv, y, ⟨F⟩⟩ := h x U (hu.mem_nhds hx)
    let g : C(interior V, V) := .inclusion interior_subset
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hxv,
      interior_subset.trans hv, y,
      F.toContinuousMap.comp ((ContinuousMap.id _).prodMap g),
      fun z => congrArg Subtype.val (F.apply_zero (g z)), fun z => F.apply_one (g z)⟩

end Test

theorem BettiRegular.good {Z : Type} [TopologicalSpace Z] (h : BettiRegular Z) :
    (Test.all Z).Good :=
  letI := h.slc
  ⟨h.metrizable, Test.local_all_iff.mpr StronglyLocallyContractibleSpace.locallyContractible,
   Test.subdivides_all⟩

end OAI.NumberTheory.Transcendence.Betti

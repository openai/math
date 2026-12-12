module

public import OAI.NumberTheory.Transcendence.Deep.Et.BettiEfface
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular

import OAI.NumberTheory.Transcendence.MixedTate.Nori.Component
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import Mathlib.Topology.Separation.Connected
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! # Pointed étale effacement of singular cohomology -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Betti

variable {K : Type} [Field K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {s : (Sp K).pt ℂ} {i : ℤ}


private def EffaceableCoefficientMap (s : (Sp K).pt ℂ) (i : ℤ) (u : M →+ N) : Prop :=
  ∀ (X : SchFT K) (x : X.pt s) (a : cohom M (X.pt s) i),
    ∃ (Y : SchFT K) (y : Y.pt s) (f : Y ⟶ X), f.pt y = x ∧ Etale f.hom ∧
      (post _ u).H i ((pull M (f.an s)).H i a) = 0

private lemma EffaceableCoefficientMap.zero : EffaceableCoefficientMap s i (0 : M →+ N) :=
  fun X x _ => ⟨X,x,𝟙 X,by simp,by simp only [SFT.id_hom]; infer_instance,by simp⟩

lemma EffaceableCoefficientMap.add {u v : M →+ N} (hu : EffaceableCoefficientMap s i u) (hv : EffaceableCoefficientMap s i v) :
    EffaceableCoefficientMap s i (u+v) := by
  intro X x a
  obtain ⟨Y,y,f,rfl,_,k⟩ := hu X x a
  obtain ⟨Z,z,g,rfl,_,l⟩ := hv Y y ((pull M (f.an s)).H i a)
  refine ⟨Z,z,g ≫ f,by rw [SFT.pt_comp],by rw [SFT.comp_hom]; infer_instance,?_⟩
  rw [SFT.comp_an, pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, post_add,
    Cx.Hom.add_H, AddMonoidHom.add_apply, l, add_zero,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, post_pull, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, k, map_zero]

section

variable [EtIntegralBC.{0}] [ZigComparison] [ArtinComparison]

private lemma effaceable_comp_zmod {m : ℕ} [NeZero m] (hi : 0 < i) (p : M →+ ZMod m) (q : ZMod m →+ N) :
    EffaceableCoefficientMap s i (q.comp p) := by
  intro X x a
  obtain ⟨Y,f,et,sur,e⟩ := Refine.locallyEffaceable_zmod s X m i hi ((post _ p).H i a)
  change (pull (ZMod m) (f.an s)).H i ((post _ p).H i a) = 0 at e
  obtain ⟨y,r⟩ := (f.hom.mem_range_an f.over x).mpr (sur.1 _)
  refine ⟨Y,y,f,r,et,?_⟩
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_pull, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply] at e
  rw [post_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, e, map_zero]

private lemma effaceable_id_of_pos [Finite M] (hi : 0 < i) :
    EffaceableCoefficientMap s i (AddMonoidHom.id M) := by
  classical
  obtain ⟨ι,_,n,pos,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' M
  let c : M ≃+ ∀ j, ZMod (n j) := e.trans (DirectSum.addEquivProd _)
  let p (j) : M →+ ZMod (n j) := (Pi.evalAddMonoidHom _ j).comp c.toAddMonoidHom
  let q (j) : ZMod (n j) →+ M := c.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun k => ZMod (n k)) j)
  have dc : AddMonoidHom.id M = ∑ j : ι, (q j).comp (p j) := by
    ext x
    rw [AddMonoidHom.finsetSum_apply]
    change x = ∑ j : ι, c.symm (Pi.single j (c x j))
    rw [← map_sum, Finset.univ_sum_single, c.symm_apply_apply]
  rw [dc]
  apply Finset.sum_induction _ _ (fun _ _ => EffaceableCoefficientMap.add) EffaceableCoefficientMap.zero
  intro j _
  have : NeZero (n j) := ⟨(lt_trans zero_lt_one (pos j)).ne'⟩
  exact effaceable_comp_zmod hi _ _

end

@[expose] public def PointedEffacement (K : Type) [Field K] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Finite M] {s : (Sp K).pt ℂ} {i : ℤ}
    (X : SchFT K) (x : X.pt s) (a : cohom M (X.pt s) i)
    (_ : (pull M (.const Unit x)).H i a = 0),
    ∃ (Y : SchFT K) (y : Y.pt s) (f : Y ⟶ X), f.pt y = x ∧ Etale f.hom ∧
      (pull M (f.an s)).H i a = 0

public theorem PointedEffacement.holds [EtIntegralBC.{0}] [ZigComparison] [ArtinComparison]
    [IsAlgClosed K] [AnRegular] : PointedEffacement K := by
  intro M _ _ s i X x a ha
  by_cases pos : 0 < i
  · obtain ⟨Y,y,f,e,et,k⟩ := effaceable_id_of_pos pos X x a
    exact ⟨Y,y,f,e,et, by simpa using k⟩
  -- Restrict to the connected component of the chosen point.
  have := MixedTate.finite_cc X.X
  let z := x.val.support
  let U : X.X.Opens := ⟨_, (isOpen_discrete {ConnectedComponents.mk z}).preimage
    ConnectedComponents.continuous_coe⟩
  let Y := X.openSub U
  let f : Y ⟶ X := X.openImm U
  obtain ⟨y,r⟩ := (f.mem_range_analytic_pt x).mpr (show z ∈ Set.range U.ι from
    U.range_ι.symm.subset (Eq.refl _))
  refine ⟨Y,y,f,r,inferInstance,?_⟩
  rcases lt_or_eq_of_le (not_lt.mp pos) with neg | rfl
  · exact (Cx.IsGE.H Betti.isGE i neg).elim ..
  have : PathConnectedSpace (Y.pt s) := by
    have := (Y.bettiRegular s).slc
    rw [pathConnectedSpace_iff_connectedSpace, Y.connected_complex_pt_iff]
    change ConnectedSpace ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z})
    rw [connectedComponents_preimage_singleton, ← isConnected_iff_connectedSpace]
    exact isConnected_connectedComponent
  obtain ⟨m,hm⟩ := constClass_bijective.2 ((pull M (f.an s)).H 0 a)
  have c : ContinuousMap.const Unit x = (f.an s).comp (.const Unit y) :=
    ContinuousMap.ext fun _ => r.symm
  rw [c, pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, ← hm, pull_constClass] at ha
  rw [← hm, show m = 0 from constClass_injective (X := Unit) (ha.trans (map_zero _).symm),
    map_zero]

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

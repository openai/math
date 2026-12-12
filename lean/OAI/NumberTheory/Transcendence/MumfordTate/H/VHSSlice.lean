module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSliceSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSpec
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSLineTest
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSTransversal
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Params
import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-!
# Periods and transversal slices: finiteness step
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology Analytic AlgebraicGeometry CategoryTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {U : Set E}

open SFT in
omit [FiniteDimensional ℂ E] in
lemma ParamOpen.cover (h : ParamOpen U) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp ℂ) (_ : Smooth π) (_ : QuasiCompact π)
      (s : (Sp ℂ).pt ℂ) (e : π.An s → E),
      Set.range e = U ∧
      ∀ {n : ℕ} (p : (Fin n → ℂ) → π.An s) x, HolIsoAt p x →
        AnalyticAt ℂ (e ∘ p) x ∧ Function.Injective (fderiv ℂ (e ∘ p) x) := by
  obtain ⟨ι, b, _, hb⟩ := h
  let := Fintype.ofFinite ι
  choose q hq hu using fun x : U => hb x x.property
  let P := Params ι ℂ
  let s := Sp.pt (RingHom.id ℂ)
  let T : P.X.Opens := ⨆ x : U, PrimeSpectrum.basicOpen (q x)
  let g := T.ι.an (show T.ι ≫ P.π = _ from rfl) (s := s)
  let c : P.pt s → (ι → ℂ) := Params.coord
  refine ⟨_, T.ι ≫ P.π, inferInstance, inferInstance, s, b.symm ∘ c ∘ g, ?_, ?_⟩
  · have hr (a : P.pt s) :
        a ∈ Set.range g ↔ ∃ x, (q x).eval (c a) ≠ 0 := by
      unfold g
      rw [Scheme.Hom.range_an_support, T.range_ι]
      change a.val.support ∈ T ↔ _
      exact TopologicalSpace.Opens.mem_iSup.trans
        (exists_congr (fun x => Params.mem_basicOpen a (q x)))
    apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      obtain ⟨x,hx⟩ := (hr _).mp ⟨z,rfl⟩
      exact hu x _ (by simpa using hx)
    · intro x hx
      let a : P.pt s := Params.mkPt s (b x)
      have ha : c a = b x := Params.coord_mkPt ..
      obtain ⟨z,hz⟩ := (hr a).mpr ⟨⟨x,hx⟩, by rw [ha]; exact hq ⟨x,hx⟩⟩
      exact ⟨z, by simp [hz, ha]⟩
  · intro n p x hp
    have hc (a) : HolIsoAt c a :=
      ((Params.chart _).holIsoAt_an (x := a) (Params.x ℂ)
        (fun i => Params.reg_x ℂ i _ (Set.mem_univ _))).congr
          (.of_forall fun _ => funext (Params.eval_x _))
    have hi : HolIsoAt (c ∘ g ∘ p) x :=
      (hc _).comp ((T.ι.holIsoAt_an _ _).comp hp)
    have anc := hi.holImmersionAt.holAt.analyticAt
    let L := b.symm.toLinearMap.toContinuousLinearMap
    refine ⟨(L.analyticAt _).comp anc, ?_⟩
    change Function.Injective (fderiv ℂ (L ∘ c ∘ g ∘ p) x)
    rw [fderiv_comp _ L.differentiableAt anc.differentiableAt, L.fderiv]
    exact b.symm.injective.comp hi.holImmersionAt.fderiv_injective

universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

lemma param_finite
    (ff : FiniteFibers.{u})
    (op : ParamOpen U) {obs : E → Set (Fil V)} {good : E → Prop}
    (h : ∀ x ∈ U, M.VarAt obs x (good x)) (β : Fil V) :
    {x ∈ U | good x ∧ β ∈ obs x}.Finite := by
  obtain ⟨X, π, _, _, s, e, rfl, he⟩ := op.cover
  let A := {a | good (e a)}
  have vary : M.Variation (obs ∘ e) A := by
    intro n p x hp
    have : CompleteSpace E := FiniteDimensional.complete ℂ _
    obtain ⟨ha, hi⟩ := he p x hp
    exact (h _ ⟨p x,rfl⟩).comp (p := e ∘ p) ha hi
  refine ((ff _ s M _ _ vary β).image e).subset ?_
  rintro _ ⟨⟨a,rfl⟩,h⟩
  exact ⟨a,h,rfl⟩

open Transversal in
lemma locus_finite
    (ff : FiniteFibers.{u})
    (op : ParamOpen U) {obs : E → Set (Fil V)} {W : E → Submodule ℂ E}
    (lift : ∀ x ∈ U, M.Bound obs x (W x)) (β : Fil V)
    (n : ℕ) (A : E →L[ℂ] (Fin n → ℂ)) (y : Fin n → ℂ) :
    (locus {x ∈ U | β ∈ obs x} W A y).Finite := by
  rcases (locus {x ∈ U | β ∈ obs x} W A y).eq_empty_or_nonempty with h|⟨a, _, ha, _⟩
  · rw [h]; exact Set.finite_empty
  let K := LinearMap.ker A.toLinearMap
  let p : K → E := fun z => a + K.subtypeL z
  let good (z : K) := ∀ v ∈ W (p z), A v = 0 → v = 0
  have test (z : K) (hz : p z ∈ U) : M.VarAt (obs ∘ p) z (good z) := by
    apply (lift _ hz).varAt (analyticAt_const.add (K.subtypeL.analyticAt _))
    intro hg d hd
    have eqn : fderiv ℂ p z = K.subtypeL := by
      unfold p
      rw [fderiv_const_add, K.subtypeL.fderiv]
    rw [eqn] at hd
    exact Subtype.ext (hg _ hd d.property)
  have h := param_finite ff (op.affine a K.subtype) test β
  apply (h.image p).subset
  rintro x ⟨⟨hx,hb⟩,he,hg⟩
  have : ∃ z, p z = x :=
    ⟨⟨x - a, show A (x-a) = 0 by rw [map_sub, he, ha, sub_self]⟩, add_sub_cancel ..⟩
  obtain ⟨z,rfl⟩ := this
  exact ⟨z, ⟨hx,hg,hb⟩, rfl⟩

public theorem Slice.assemblyStep (ff : FiniteFibers.{u}) : Slice.{u} where
  iso_finite := Model.finite_iso
  line_sub _ _ _ _ := LineTest.line_sub
  finite_classes U R W op rel mot M obs inv lift β := by
    have bound := fun x hx => Model.bound_of_test (lift x hx)
    let fiber := {x ∈ U | β ∈ obs x}
    have rel' : Equivalence (fun x y : fiber => R x y) :=
      rel.comap (fun x : fiber => ⟨x, x.property.1⟩)
    have mo : Motions fiber R W := by
      rintro x ⟨hx,hb⟩
      obtain ⟨ι,inst,p,a,f,poly,ha,hp,hm,hr⟩ := mot x hx
      refine ⟨ι,inst,p,a,f,poly,ha,hp,fun t ht => ?_,hr⟩
      obtain ⟨hy,he⟩ := hm t ht
      exact ⟨⟨hy, (inv x hx _ hy he) ▸ hb⟩, he⟩
    have tan : Transversal.TangentBound fiber W := by
      intro ι _ f a ha hb
      exact (bound _ hb.self_of_nhds.1).tangent ha (hb.mono (fun _ h => h.2))
    obtain ⟨S, hs, fin, cover⟩ :=
      Transversal.finite_classes rel' mo tan (locus_finite ff op bound β)
    exact ⟨S, fun _ hx => (hs hx).1, fin, fun x hx hb => cover x ⟨hx,hb⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

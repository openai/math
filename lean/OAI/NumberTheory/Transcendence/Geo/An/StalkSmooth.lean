module

public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf

import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.An.Henselian

/-!
# Analytic stalks in the smooth case

The canonical map from the analytic local ring to germs of holomorphic
functions is an isomorphism at smooth points. We also provide a computation
of the analytic local ring for affine schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Analytic

section pull

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X} {f : X → Y}

lemma HolImmersionAt.surjective_pull (h : HolImmersionAt f x) :
    Surjective (HolOs.pull f h.holAt) := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  intro a
  have ha : HolAt a.rep (g (f x)) := by rw [show g (f x) = x from e.eq_of_nhds]; exact a.holAt_rep
  refine ⟨holGerm _ (a.rep ∘ g), ?_⟩
  rw [HolOs.pull_holGerm _ _ (ha.comp hg)]
  exact (holGerm_congr (e.fun_comp a.rep)).trans a.holGerm_rep

lemma HolIsoAt.bijective_pull (h : HolIsoAt f x) :
    Bijective (HolOs.pull f h.holAt) := by
  refine ⟨fun a b e => HolOs.ext_rep ?_, h.holImmersionAt.surjective_pull⟩
  rw [← h.map_nhds_eq]
  exact (HolOs.rep_pull f h.holAt a).symm.trans (e.symm ▸ HolOs.rep_pull f h.holAt b)

end pull

end OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
    [CommRing B] [Algebra ℂ B] [HolRing B]
    (f : Hom A B) (hf : Bijective f)

def inv : Hom B A where
  toAlgHom := (AlgEquiv.ofBijective f.toAlgHom hf).symm.toAlgHom
  value' b := (f.value_apply _).symm.trans
    (congrArg value ((AlgEquiv.ofBijective f.toAlgHom hf).apply_symm_apply b))
  op' g v := hf.1 (by
    rw [map_op]
    exact ((AlgEquiv.ofBijective f.toAlgHom hf).apply_symm_apply _).trans
      (congrArg (op g) (funext fun i =>
        ((AlgEquiv.ofBijective f.toAlgHom hf).apply_symm_apply (v i)).symm)))

@[simp] lemma apply_inv (b : B) : f (f.inv hf b) = b :=
  (AlgEquiv.ofBijective f.toAlgHom hf).apply_symm_apply b

@[simp] lemma inv_apply (a : A) : f.inv hf (f a) = a :=
  hf.1 (apply_inv ..)

lemma bijective_inv : Bijective (f.inv hf) :=
  ⟨LeftInverse.injective (f.apply_inv hf), fun a => ⟨_,f.inv_apply hf a⟩⟩

end OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom

namespace AlgebraicGeometry.Scheme.Hom

open HolRing

variable {X S : Scheme.{0}} {π : X ⟶ S} {s : S.pt ℂ} {x : π.An s}

lemma Chart.AOs_ext {ι : Type*} {z : ι → X.Os x.1.support} (h : π.Chart x.1.support z)
    {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    {φ ψ : HolRing.Hom (π.AOs x) B}
    (e : ∀ i, φ (π.anOs x (z i)) = ψ (π.anOs x (z i))) : φ = ψ := by
  have := HolRing.isLocalRing B
  suffices φ.toRingHom.comp (π.anOs x) = ψ.toRingHom.comp (π.anOs x) from
    π.AOs_ext x (RingHom.congr_fun this)
  refine h.formal.unramCoord.ext_local h.fpAt.essFiniteType
    (p := value.toRingHom) (RingHom.ext fun r =>
      (φ.value_apply _).trans (ψ.value_apply _).symm) (RingHom.ext fun b => ?_) e
  obtain ⟨u,_,rfl⟩ := S.exists_regAt b
  change φ (π.anRaw s (π.rawMap u) x) = ψ (π.anRaw s (π.rawMap u) x)
  rw [anRaw_base]
  exact (φ.toAlgHom.commutes (s.eval u)).trans (ψ.toAlgHom.commutes _).symm

lemma «SmoothAt».bijective_anHolOs (hx : π.SmoothAt x.1.support) :
    Bijective (π.anHolOs x) := by
  obtain ⟨z,hz,h⟩ := hx.exists_chart_raw
  let c := fun (p : π.An s) i => p.1.eval (z i)
  have hc : HolIsoAt c x := h.holIsoAt_an z hz
  let v i := π.anOs x (z i x.1.support)
  have hv : value ∘ v = c x := funext fun i => π.value_anOs _ _
  let E := HolOs.eval v hv
  let P := (π.anHolOs x).comp E
  have he : P = HolOs.pull c hc.holAt := by
    refine HolOs.hom_coord_ext fun i => ?_
    dsimp only [P, E]
    rw [HolRing.Hom.comp_apply, HolOs.eval_coord, HolOs.coord,
      HolOs.pull_holGerm _ _ (regAt_apply i)]
    exact π.anHolOs_anRaw (hz i)
  have hp : Bijective P := he.symm ▸ hc.bijective_pull
  refine ⟨?_, fun b => let ⟨a,ha⟩ := hp.2 b; ⟨E a,ha⟩⟩
  have eqn : (E.comp (P.inv hp)).comp (π.anHolOs x) = HolRing.Hom.id _ := by
    refine h.AOs_ext fun i => ?_
    change E (P.inv hp (π.anHolOs x (v i))) = v i
    have ei : E (HolOs.coord _ i) = v i := HolOs.eval_coord ..
    rw [← ei]
    exact congrArg E (P.inv_apply hp _)
  exact LeftInverse.injective (g := E.comp (P.inv hp)) (DFunLike.congr_fun eqn)

lemma bijective_anHolOs (π : X ⟶ S) [Smooth π] (x : π.An s) :
    Bijective (π.anHolOs x) :=
  (π.smoothAt _).bijective_anHolOs

lemma bijective_anHol (π : X ⟶ S) [Smooth π] (x : π.An s) :
    Bijective ((π.anHol s).stalk x) :=
  π.bijective_anHolOs x

lemma EtaleAt.bijective_mapAOs {Y : Scheme.{0}} {f : X ⟶ Y} {ρ : Y ⟶ S}
    (h : f.EtaleAt x.1.support)
    (w : f ≫ ρ = π ≫ 𝟙 S) {y : ρ.An s} (e : f.pt x.1 = y.1) :
    Bijective (f.mapAOs (𝟙 S) w x y e) := by
  apply mapAOs_bijective_of
  intro C _ _ _ v hv hρ
  have := HolRing.henselianLocalRing C
  obtain ⟨z, hz, hz'⟩ := h.smoothAt.exists_lift_henselian
    (p := value.toRingHom) (fun c => ⟨_, value.commutes c⟩) (e.trans hv.symm)
  refine ⟨z, ⟨hz,?_,hz'⟩, fun u hu => ?_⟩
  · rwa [← hz', ← pt.pt_comp,w,Category.comp_id] at hρ
  · exact (h.ext_local (by rw [← z.support_map value.toRingHom, hz])
      (hz.trans hu.1.symm) (hz'.trans hu.2.2.symm)).symm

lemma EtaleAt.bijective_mapASheaf {Y : Scheme.{0}} {f : X ⟶ Y} {ρ : Y ⟶ S}
    (h : f.EtaleAt x.1.support) (w : f ≫ ρ = π) :
    Bijective ((f.mapASheaf w).stalk x) :=
  h.bijective_mapAOs (by simpa using w) (y := f.an w x) rfl

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Sp

open HolRing

variable {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A}
  {s : (Sp R).pt ℂ} {c : A →+* ℂ}
  (x : (Sp.map σ).An s) (hc : x.1.toRingHom = c)

include hc in
private lemma base : c.comp σ = s.toRingHom := by
  have e := x.2
  rw [Sp.map_pt, hc] at e
  exact (Sp.toRingHom_pt _).symm.trans (congrArg Scheme.pt.toRingHom e)

def freeToAOs : Hom (Free σ c) ((Sp.map σ).AOs x) :=
  Free.lift σ c ((Sp.map σ).anJet x).toRingHom
    (by
      have e := congrArg Scheme.pt.toRingHom ((Sp.map σ).value_anJet x)
      rw [toRingHom_map, hc] at e
      exact RingHom.congr_fun e)
    (by
      have e := congrArg Scheme.pt.toRingHom ((Sp.map σ).pt_anJet x)
      rw [Sp.map_pt, toRingHom_pt, toRingHom_map, ← base x hc] at e
      exact RingHom.congr_fun e)

lemma freeToAOs_ι (a : A) :
    freeToAOs x hc (Free.ι σ c a) = (Sp.map σ).anRaw s (Sp.raw a) x := by
  rw [freeToAOs, Free.lift_ι, ← eval_raw, Scheme.Hom.eval_anJet]

lemma aOs_ext {B : Type} [CommRing B] [Algebra ℂ B] [HolRing B]
    {φ ψ : Hom ((Sp.map σ).AOs x) B}
    (e : ∀ a, φ ((Sp.map σ).anRaw s (Sp.raw a) x) = ψ ((Sp.map σ).anRaw s (Sp.raw a) x)) :
    φ = ψ := by
  refine (Sp.map σ).anJet_ext x ?_
  apply Function.LeftInverse.injective pt_toRingHom
  apply RingHom.ext
  intro a
  have := isLocalRing B
  rw [← eval_raw, ← eval_raw, Scheme.pt.eval_map, Scheme.pt.eval_map, Scheme.Hom.eval_anJet]
  exact e a

def aOsToFree : Hom ((Sp.map σ).AOs x) (Free σ c) :=
  (Sp.map σ).liftJet x (Sp.pt (Free.ι σ c))
    (by
      apply Function.LeftInverse.injective pt_toRingHom
      rw [toRingHom_map, toRingHom_pt, hc]
      exact RingHom.ext (Free.value_ι σ c))
    (by
      apply Function.LeftInverse.injective pt_toRingHom
      rw [map_pt, toRingHom_pt, toRingHom_pt, toRingHom_map, ← base x hc]
      exact RingHom.ext (Free.ι_base σ c))

lemma aOsToFree_anRaw (a : A) :
    aOsToFree x hc ((Sp.map σ).anRaw s (Sp.raw a) x) = Free.ι σ c a := by
  have := isLocalRing (Free σ c)
  rw [aOsToFree, Scheme.Hom.liftJet_anRaw, eval_raw, toRingHom_pt]

lemma bijective_freeToAOs : Bijective (freeToAOs x hc) := by
  have l : (aOsToFree x hc).comp (freeToAOs x hc) = Hom.id _ :=
    Free.hom_ext (by simp [freeToAOs_ι, aOsToFree_anRaw])
  have r : (freeToAOs x hc).comp (aOsToFree x hc) = Hom.id _ :=
    aOs_ext x (by simp [aOsToFree_anRaw, freeToAOs_ι])
  exact ⟨LeftInverse.injective (g := aOsToFree x hc) (DFunLike.congr_fun l),
    fun a => ⟨_, DFunLike.congr_fun r a⟩⟩

end AlgebraicGeometry.Sp

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing.Free

open AlgebraicGeometry

lemma exists_model {R A : Type} [CommRing R] [CommRing A]
    {σ : R →+* A} (h : σ.Smooth) (c : A →+* ℂ) :
    ∃ (n : ℕ) (p : Cn n) (φ : Hom (Free σ c) (HolOs p)), Bijective φ := by
  have : Smooth (Sp.map σ) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr h
  let x : (Sp.map σ).An ((Sp.map σ).pt (Sp.pt c)) := ⟨Sp.pt c, rfl⟩
  obtain ⟨e, hx⟩ := hasDim_cdim x
  have he := e.holIsoAt hx
  refine ⟨_, e x, ((HolOs.pull e he.holAt).inv he.bijective_pull).comp
    (((Sp.map σ).anHolOs x).comp (Sp.freeToAOs x (Sp.toRingHom_pt c))), ?_⟩
  exact ((HolOs.pull e he.holAt).bijective_inv he.bijective_pull).comp
    (((Sp.map σ).bijective_anHolOs x).comp (Sp.bijective_freeToAOs x (Sp.toRingHom_pt c)))

end OAI.NumberTheory.Transcendence.Analytic.HolRing.Free

module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Proj.Renders
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Choosing the two sections

We need two very ample hypersurface sections on X with Lefschetz
properties on the residue fiber:

* They have SNC together.
* On the complement of the second, their ratio has only Morse
  critical points and all critical values are distinct.

We formulate the conditions we need just on rational points.
We take quadratic forms in coordinates of a projective embedding.
Thus we can lift coefficients from the residue field. Over the field
we argue by Bertini twice; in choosing the numerator we intersect
the Bertini condition with the generic Morse condition from
perturbations.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

open SFT

variable {k : Type} [Field k]

section

variable {S : Scheme.{0}} {X : SFT S}

/-- First-order transversality at points where at least one section vanishes. -/
@[expose] public def Transverse (p : S.pt k) (r t : X.X.Raw) : Prop :=
  ∀ (x : X.pt p) (a b : k), ∃ v : X.π.Tangent x.val,
    (x.val.eval r = 0 → v.raw r = a) ∧
    (x.val.eval t = 0 → v.raw t = b)

/-- Simple critical behavior on a subset of the rational points. -/
public structure SimpleOn (p : S.pt k) (P : X.pt p → Prop) (g : X.X.Raw) : Prop where
  morse (x : X.pt p) : P x → X.π.Critical x.val g → X.π.Morse x.val g
  unique (x y : X.pt p) (px : P x) (py : P y)
    (hx : X.π.Critical x.val g) (hy : X.π.Critical y.val g) :
    x.val.eval g = y.val.eval g → x = y

@[expose] public def MorseRatio (p : S.pt k) (r t : X.X.Raw) : Prop :=
  SimpleOn p (fun x ↦ x.val.eval t ≠ 0) (r * X.X.rinv t)

public structure GoodPair (p : S.pt k) (r t : X.X.Raw) : Prop where
  transverse : Transverse p r t
  ratio : MorseRatio p r t


open Scheme.Hom Scheme.pt

variable {T : Scheme.{0}} {Y : SFT T} {p : S.pt k} {q : T.pt k}

private lemma simple_descent
    (a : Y.X ⟶ X.X) (b : T ⟶ S) (sq : a ≫ X.π = Y.π ≫ b)
    {P : X.pt p → Prop} {Q : Y.pt q → Prop}
    (lift : ∀ x, P x → ∃ y, Q y ∧ ∃ e : a.pt y.val = x.val,
      Function.Surjective (a.dPt b sq e))
    {g : X.X.Raw} (h : SimpleOn q Q (a.rawMap g)) :
    SimpleOn p P g where
  morse x hx hc :=
    let ⟨_,hy,e,hs⟩ := lift x hx
    Morse.of_map a b sq e hs (h.morse _ hy (hc.map a b sq e))
  unique x x' hx hx' hc hc' eq := by
    obtain ⟨y,hy,e,-⟩ := lift x hx
    obtain ⟨y',hy',e',-⟩ := lift x' hx'
    have := h.unique y y' hy hy' (hc.map a b sq e) (hc'.map a b sq e')
      (by rw [← eval_pt, ← eval_pt, e, e', eq])
    exact Subtype.ext (by rw [← e, ← e', this])

private lemma GoodPair.desc {b : T ⟶ S} (a : Cart b Y X) (hp : b.pt q = p)
    {r t : X.X.Raw}
    (h : GoodPair q (a.hom.rawMap r) (a.hom.rawMap t)) :
    GoodPair p r t := by
  subst p
  constructor
  · intro x c d
    obtain ⟨y,rfl⟩ := a.pt_bijective.surjective x
    obtain ⟨v,hc,hd⟩ := h.transverse y c d
    refine ⟨a.hom.dPt b a.pb.w (a.pt_val y).symm v, ?_, ?_⟩
    · intro h
      rw [a.pt_val, eval_pt] at h
      rw [dPt_raw, hc h]
    · intro h
      rw [a.pt_val, eval_pt] at h
      rw [dPt_raw, hd h]
  · have hr := h.ratio
    unfold MorseRatio at hr ⊢
    rw [← rawMap_rinv, ← map_mul] at hr
    refine simple_descent _ _ a.pb.w ?_ hr
    intro x hx
    obtain ⟨y,rfl⟩ := a.pt_bijective.surjective x
    rw [a.pt_val, eval_pt] at hx
    exact ⟨y, hx, (a.pt_val y).symm, (bijective_dPt_of_isPullback a.pb _).2⟩

end

variable {X : SchFT k} {ι : Type} [Fintype ι]

open Scheme.Hom Scheme.pt Filter

private lemma transverse_snc {κ : Type} {D : κ → X.X.IdealSheafData}
    (h : X.π.SNC D) (z : κ → X.X.Raw)
    (hz : ∀ i x, (D i).stalk x = Ideal.span {z i x})
    (x : X.X.pt k) (c : κ → k) :
    ∃ v : X.π.Tangent x, ∀ i, x.eval (z i) = 0 → v.raw (z i) = c i := by
  obtain ⟨v,hv⟩ := Coord.surjective_tangent_raw (p := x)
    (fun i : active x.support D ↦ z i)
    ((h.sncAt _).coord_of_gens fun i ↦ hz _ _) (fun i ↦ c i)
  refine ⟨v, fun i hi ↦ hv ⟨i, ?_⟩⟩
  rw [Scheme.IdealSheafData.mem_support_iff_stalk_le, hz, Ideal.span_singleton_le_iff_mem,
    ← x.ker_evalOs_eq_maximalIdeal]
  exact hi

private lemma simple_open (U : X.X.Opens) {g : X.X.Raw}
    (h : SimpleMorse (X.openSub U) ((X.openImm U).hom.rawMap g))
    (P : X.ratPt → Prop) (hP : ∀ x, P x → x.val.support ∈ U) :
    SimpleOn _ P g := by
  let i := X.openImm U
  refine simple_descent i.hom (𝟙 _) (by rw [i.over, Category.comp_id])
    (Q := fun _ : (X.openSub U).ratPt ↦ True) ?_
    ⟨fun x _ ↦ h.morse x, fun x y _ _ ↦ h.inj x y⟩
  intro x hx
  have hx' : x.val.support ∈ Set.range i.hom := ⟨⟨_,hP x hx⟩, rfl⟩
  obtain ⟨y,e⟩ := (mem_range_pt_iff i.hom x.val).mpr hx'
  have ey := calc
    (X.openSub U).π.pt y = (i.hom ≫ X.π).pt y := by rw [i.over]
    _ = Sp.pt (.id k) := by rw [Scheme.pt.pt_comp, e]; exact x.property
  exact ⟨⟨y,ey⟩, trivial, e, ((i.hom.etaleAt _).bijective_relD i.over e).2⟩

private lemma generally_ratio [IsAlgClosed k] [Smooth X.π]
    {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
    {s : ι → X.X.Raw} (hs : PSpace.HasCoords g s)
    {h : (Fin 2 → ι) → X.X.Raw} (eh : ∀ j, h j = ∏ a, s (j a))
    {L : X.X.Line} (hr : ∀ j, L.Reg (h j))
    {t : X.X.Raw} (ht : L.Reg t) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in generalCoefficients _ k, MorseRatio (Sp.pt (.id k)) (X.π.linCombo c h) t := by
  let U := X.X.unitOpen t
  let B := X.openSub U
  let i : B ⟶ X := X.openImm U
  have : Smooth B.π := by rw [← i.over]; infer_instance
  have : Mono (prod.lift B.π (i.hom ≫ g)) := by
    rw [← i.over]
    rw [← prod.comp_lift]; infer_instance
  have tu (x : B.X) : IsUnit (i.hom.rawMap t x) :=
    (i.hom.isUnit_rawMap ..).mpr (ht.mem_unitOpen.mp x.property)
  let u := B.X.rinv (i.hom.rawMap t)
  have render : B.Renders (fun j ↦ i.hom.rawMap (h j) * u) := by
    simp_rw [eh, map_prod]
    exact renders_quadratic (hs.comp i.hom) _ fun x ↦
      IsUnit.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv (tu x)))
  filter_upwards [render.generally_simple_morse (fun j x _ ↦
    ((hr j).pull i.hom x).mul_rinv (ht.pull i.hom x) (tu x)) h2] with c hc
  refine simple_open U ?_ _ ?_
  · change B.SimpleMorse (i.hom.rawMap _)
    rw [map_mul, rawMap_rinv, X.π.rawMap_linCombo' c h i.hom B.π i.over,
      ← B.π.linCombo_mul]
    exact hc
  · intro x hx
    exact ht.mem_unitOpen.mpr ((isUnit_map_iff x.val.evalOs _).mp (isUnit_iff_ne_zero.mpr hx))

private lemma exists_pair_field [IsAlgClosed k] [Smooth X.π]
    {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
    {s : ι → X.X.Raw} (hs : PSpace.HasCoords g s)
    {h : (Fin 2 → ι) → X.X.Raw} (eh : ∀ j, h j = ∏ a, s (j a))
    {L : X.X.Line} (hr : ∀ j, L.Reg (h j))
    (h2 : (2 : k) ≠ 0) :
    ∃ c d, GoodPair (Sp.pt (.id k)) (X.π.linCombo c h) (X.π.linCombo d h) := by
  have hj (x : X.X) : X.π.JetSeparatesAt x h := by
    rw [funext eh]; exact (hs.jetSeparatesAt X.π x).pow (by decide)
  have first : X.π.SNC (fun _ : Empty ↦ ⊥) := snc_empty.mpr inferInstance
  -- Choose denominator `t` by Bertini.
  obtain ⟨d,I,eI,snc⟩ := (first.bertini (LineBundle.reg_zero L) hr hj).exists
  let t := X.π.linCombo d h
  have ht : L.Reg t := X.π.reg_sum_spCoord hr d
  -- Simultaneously impose the Morse condition and Bertini
  -- for the numerator against t.
  obtain ⟨c,hm,J,eJ,both⟩ := ((generally_ratio hs eh hr ht h2).and
    (snc.bertini (LineBundle.reg_zero L) hr hj)).exists
  refine ⟨c,d,?_,hm⟩
  intro x a b
  simp only [zero_add] at eI eJ
  obtain ⟨v,hv⟩ := transverse_snc both (fun j ↦ j.elim (X.π.linCombo c h) (fun _ ↦ t))
    (by rintro (_ | (_ | j)); exact eJ; exact eI; cases j)
    x.val (fun j ↦ j.elim a (fun _ ↦ b))
  exact ⟨v, hv none, hv (some none)⟩

public theorem exists_pair {R : Type} [CommRing R] [IsAlgClosed k]
    (σ : R →+* k) (sur : Function.Surjective σ)
    (X : SchFT R) [IsProjective X.π] [Smooth X.π] (h2 : (2 : k) ≠ 0) :
    ∃ (L : X.X.Line) (r t : X.X.Raw), L.IsVeryAmple X.π ∧ L.Reg r ∧ L.Reg t ∧
      GoodPair (Sp.pt σ) r t := by
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨ι,_,s,hs,hg⟩ := LineBundle.isVeryAmple_iff.mp hL
  let := Fintype.ofFinite ι
  let h (j : Fin 2 → ι) := ∏ a, s (j a)
  have hr (j) : (L ^ 2).Reg (h j) := by
    unfold h
    rw [pow_two, Fin.prod_univ_two]
    exact (hs.reg _).mul (hs.reg _)
  let Y := X.baseChange (Sp.map σ)
  let i : Cart _ Y X := X.cart (Sp.map σ)
  have : Smooth Y.π := MorphismProperty.of_isPullback i.pb inferInstance
  have : Mono (prod.lift Y.π (i.hom ≫ hs.hom)) :=
    (isPullback_prodLift_of_isPullback i.pb hs.hom).mono_snd_of_mono
  let j := fun a ↦ i.hom.rawMap (h a)
  obtain ⟨c,d,pair⟩ := exists_pair_field (X := Y)
    (hs.hasCoords.comp i.hom) (h := j)
    (fun _ ↦ map_prod _ _ _) (fun a ↦ (hr a).pull _) h2
  -- Lift each linear combination through the surjective coefficient map.
  have lift (v : (Fin 2 → ι) → k) :
      ∃ t, (L ^ 2).Reg t ∧ i.hom.rawMap t = Y.π.linCombo v j := by
    choose v' hv using fun a ↦ sur (v a)
    refine ⟨X.π.linCombo v' h, X.π.reg_sum_spCoord hr v', ?_⟩
    rw [X.π.rawMap_linCombo _ _ _ Y.π σ i.pb.w, show σ ∘ v' = v from funext hv]
  obtain ⟨r,rreg,re⟩ := lift c
  obtain ⟨t,treg,te⟩ := lift d
  refine ⟨_,r,t,hL.pow (by decide),rreg,treg,GoodPair.desc (q := Sp.pt (.id k)) i ?_ ?_⟩
  · simp
  · rw [re,te]
    exact pair

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

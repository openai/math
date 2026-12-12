module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Atlas

/-! # Blowups

Universal-property predicate `Scheme.IdealSheafData.IsBlowup`.
Formal consequences like compatibility with flat base change,
and the chart criterion for maps from affine pieces to a blowup.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

/-- A blowup of the ideal `I`: a terminal test making the ideal effective Cartier. -/
structure IsBlowup (I : X.IdealSheafData) (p : Y ⟶ X) : Prop where
  isCartier : (I.comap p).IsCartier
  universal {Z : Scheme.{u}} (f : Z ⟶ X) (hf : (I.comap f).IsCartier) :
    ∃! g, g ≫ p = f

/-- The problem to which we apply terminal atlas gluing. -/
def blowupProblem (I : X.IdealSheafData) : Problem X where
  good p := (I.comap p).IsCartier
  comp_open g _ _ h := by rw [comap_comp]; exact h.comap g
  of_local p h := isCartier_of_openImmersion fun y ↦ by
    obtain ⟨Z,g,hg,hy,h⟩ := h y
    rw [comap_comp] at h
    exact ⟨Z,g,hg,hy,h⟩

lemma isBlowup_iff (I : X.IdealSheafData) (p : Y ⟶ X) :
    I.IsBlowup p ↔ Final (P := I.blowupProblem) ⊤ p := by
  exact ⟨fun h ↦ ⟨h.isCartier, fun _ ↦ trivial, fun f hf _ ↦ h.universal f hf⟩,
    fun h ↦ ⟨h.good, fun f hf ↦ h.lift f hf (fun _ ↦ trivial)⟩⟩

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace IsBlowup

lemma final (h : I.IsBlowup p) : Final (P := I.blowupProblem) ⊤ p :=
  (isBlowup_iff ..).mp h

def lift (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier) : Z ⟶ Y :=
  (h.universal f hf).exists.choose

@[reassoc (attr := simp)]
lemma lift_fac (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier) :
    h.lift f hf ≫ p = f :=
  (h.universal f hf).exists.choose_spec

lemma unique (h : I.IsBlowup p) {f : Z ⟶ X} (hf : (I.comap f).IsCartier)
    {g g' : Z ⟶ Y} (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
  (h.universal f hf).unique hg hg'

lemma isIso (h : I.IsBlowup p) {q : Z ⟶ X} (hq : I.IsBlowup q)
    (g : Z ⟶ Y) (hg : g ≫ p = q) : IsIso g :=
  h.final.isIso hq.final g hg

lemma comp_iso (h : I.IsBlowup p) (i : Z ⟶ Y) [IsIso i] :
    I.IsBlowup (i ≫ p) where
  isCartier := by rw [comap_comp]; exact h.isCartier.comap i
  universal f hf := by
    refine ⟨h.lift f hf ≫ inv i, ?_, fun g hg ↦ ?_⟩
    · simp
    · rw [← cancel_mono i, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact h.unique hf (by rw [Category.assoc]; exact hg) (h.lift_fac ..)

lemma id (h : I.IsCartier) : I.IsBlowup (𝟙 X) :=
  ⟨by rwa [comap_id], fun f _ ↦ ⟨f, Category.comp_id _, fun g hg ↦
    (Category.comp_id g).symm.trans hg⟩⟩

lemma isIso_of_isCartier (hp : I.IsBlowup p) (h : I.IsCartier) : IsIso p :=
  (id h).isIso hp p (Category.comp_id _)

lemma baseChange (h : I.IsBlowup p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) (he : ((I.comap g).comap q).IsCartier) :
    (I.comap g).IsBlowup q where
  isCartier := he
  universal f hf := by
    rw [← comap_comp] at hf
    refine ⟨sq.lift (h.lift _ hf) f (h.lift_fac ..), sq.lift_snd .., fun a ha ↦ ?_⟩
    change a ≫ q = f at ha
    refine sq.hom_ext ?_ (ha.trans (sq.lift_snd ..).symm)
    rw [sq.lift_fst]
    exact h.unique hf (by rw [Category.assoc, sq.w, ← Category.assoc, ha]) (h.lift_fac ..)

lemma baseChangeFlat (h : I.IsBlowup p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) [Flat g] : (I.comap g).IsBlowup q := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  apply h.baseChange sq
  rw [← comap_comp, ← sq.w, comap_comp]
  exact h.isCartier.comap i

lemma isPullback_of_snd {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (h : (I.comap g).IsBlowup (pullback.snd p g)) (h' : (I.comap g).IsBlowup q)
    (e : i ≫ p = q ≫ g) : IsPullback i q p g := by
  have := h.isIso h' _ (pullback.lift_snd i q e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift i q e))
    (pullback.lift_fst i q e) (pullback.lift_snd i q e)

lemma isPullback (h : I.IsBlowup p) {g : Z ⟶ X} [Flat g] {i : W ⟶ Y} {q : W ⟶ Z}
    (h' : (I.comap g).IsBlowup q) (e : i ≫ p = q ≫ g) :
    IsPullback i q p g :=
  isPullback_of_snd (h.baseChangeFlat (IsPullback.of_hasPullback p g)) h' e

lemma restrict (h : I.IsBlowup p) (U : X.Opens) :
    (I.comap U.ι).IsBlowup (p ∣_ U) :=
  h.baseChangeFlat (isPullback_morphismRestrict p U).flip

lemma isIso_restrict (h : I.IsBlowup p) (U : X.Opens)
    (hu : ∀ x ∈ U, x ∉ I.support) : IsIso (p ∣_ U) := by
  have he : I.comap U.ι = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, ← le_bot_iff]
    exact fun x hx ↦ False.elim (hu x.1 x.2 hx)
  apply (h.restrict U).isIso_of_isCartier
  rw [he]
  exact isCartier_top

end IsBlowup

namespace Blowup

variable (I)

/-- Test maps landing in an open subscheme. -/
def overOpen (i : Z ⟶ X) [IsOpenImmersion i] : Condition I.blowupProblem where
  atPoint p y := p y ∈ Set.range i
  isOpen {Y p} _ := i.isOpenEmbedding.isOpen_range.preimage p.continuous
  natural _ _ _ e _ := by cases e; rfl

lemma covers_openCover (𝒰 : OpenCover.{u} X) : Covers (fun i ↦ overOpen I (𝒰.f i)) :=
  fun _ p _ y ↦ 𝒰.exists_eq (p y)

variable {I}

/-- Terminal chart over an open by blowing up that open. -/
lemma final_overOpen (i : Z ⟶ X) [IsOpenImmersion i] {q : W ⟶ Z}
    (h : (I.comap i).IsBlowup q) : Final (overOpen I i) (q ≫ i) where
  good := show (I.comap (q ≫ i)).IsCartier from by rw [comap_comp]; exact h.isCartier
  holds w := ⟨q w,rfl⟩
  lift f hf hc := by
    let g := IsOpenImmersion.lift i f (Set.range_subset_iff.mpr hc)
    have hg : g ≫ i = f := IsOpenImmersion.lift_fac ..
    have he : ((I.comap i).comap g).IsCartier := by rw [← comap_comp, hg]; exact hf
    refine ⟨h.lift g he, (h.lift_fac_assoc _ _ _).trans hg, fun a ha ↦
      h.unique he ?_ (h.lift_fac ..)⟩
    rw [← cancel_mono i, Category.assoc, hg]
    exact ha

lemma hasFinal_of_openCover (𝒰 : OpenCover.{u} X)
    (h : ∀ i, HasFinal (P := (I.comap (𝒰.f i)).blowupProblem) ⊤) :
    HasFinal (P := I.blowupProblem) ⊤ := by
  refine hasFinal _ (covers_openCover I 𝒰) fun i ↦ ?_
  obtain ⟨Y,p,hp⟩ := h i
  exact ⟨Y,_,final_overOpen _ ((isBlowup_iff _ _).mpr hp)⟩

end Blowup

open Blowup

lemma isBlowup_iff_openCover (𝒰 : OpenCover.{u} X) :
    I.IsBlowup p ↔ ∀ i, (I.comap (𝒰.f i)).IsBlowup (pullback.snd p (𝒰.f i)) := by
  refine ⟨fun h i ↦ h.baseChangeFlat (.of_hasPullback ..), fun h ↦ ?_⟩
  have hf i : Final (overOpen I (𝒰.f i)) (pullback.fst p (𝒰.f i) ≫ p) := by
    rw [pullback.condition]
    exact final_overOpen _ (h i)
  have hr i y (hy : (overOpen I (𝒰.f i)).atPoint p y) :
      y ∈ Set.range (pullback.fst p (𝒰.f i)) := by
    obtain ⟨x,hx⟩ := hy
    obtain ⟨z,hz,-⟩ := exists_preimage_of_isPullback (.of_hasPullback ..) y x hx.symm
    exact ⟨z,hz⟩
  have hp : I.blowupProblem.good p := by
    apply I.blowupProblem.of_local
    intro y
    obtain ⟨i,x,hx⟩ := 𝒰.exists_eq (p y)
    exact ⟨_, pullback.fst p (𝒰.f i), inferInstance, hr i y ⟨x,hx⟩, (hf i).good⟩
  rw [isBlowup_iff]
  exact final_of_local _ (covers_openCover I 𝒰) hp fun i _ ↦
    lift_through_chart p hp _ (hf i) (hr i)

namespace PrincipalCartier
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {I K : Ideal R}

lemma not_le_maximal_mul (h : PrincipalCartier I) : ¬ I ≤ maximalIdeal R * I := by
  obtain ⟨a,ha,rfl⟩ := h
  intro hle
  obtain ⟨z,hz,e⟩ := Ideal.mem_mul_span_singleton.mp
    (hle (Ideal.subset_span (Set.mem_singleton a)))
  have : z = 1 := (mul_cancel_right_mem_nonZeroDivisors ha).mp (e.trans (one_mul a).symm)
  subst z
  exact hz isUnit_one

lemma le_maximal_mul (h : PrincipalCartier I) (hle : K ≤ I) (hne : ¬ I ≤ K) :
    K ≤ maximalIdeal R * I := by
  obtain ⟨a,-,rfl⟩ := h
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
  rw [mul_comm a b] at hx ⊢
  refine Ideal.mem_mul_span_singleton.mpr ⟨b, fun (hb : IsUnit b) ↦ hne ?_, rfl⟩
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (K.unit_mul_mem_iff_mem hb).mp hx

lemma le_iff_map (h : PrincipalCartier I) (hle : K ≤ I)
    (φ : R →+* S) [IsLocalHom φ] (h' : PrincipalCartier (I.map φ)) :
    I ≤ K ↔ I.map φ ≤ K.map φ := by
  refine ⟨fun e ↦ Ideal.map_mono e, fun e ↦ ?_⟩
  by_contra hn
  have := e.trans (Ideal.map_mono (h.le_maximal_mul hle hn))
  rw [Ideal.map_mul] at this
  exact h'.not_le_maximal_mul (this.trans (Ideal.mul_mono_left (map_maximalIdeal_le φ)))

lemma le_of_iSup (h : PrincipalCartier I) {ι : Sort*} (J : ι → Ideal R)
    (e : iSup J = I) : ∃ i, I ≤ J i := by
  by_contra! hn
  exact h.not_le_maximal_mul (e.ge.trans (iSup_le fun i ↦
    h.le_maximal_mul ((le_iSup J i).trans e.le) (hn i)))

end PrincipalCartier

variable {K : X.IdealSheafData}

/-- Open condition on tests for `I` where the pullback is generated by `K`. -/
def chartCondition (hle : K ≤ I) : Condition I.blowupProblem where
  atPoint f x := (I.comap f).stalk x ≤ (K.comap f).stalk x
  isOpen {Y f} h :=
    isOpen_iff_mem_nhds.mpr fun _ hx ↦
      (show (I.comap f).IsCartier from h).fg.eventually_stalk_le hx
  natural {Y Z f g} hf hg i e z := by
    have h₁ := (show (I.comap f).IsCartier from hf).principal (i z)
    have h₂ := (show (I.comap g).IsCartier from hg).principal z
    rw [← e, comap_comp, stalk_comap] at h₂
    rw [← e, comap_comp, comap_comp, stalk_comap _ i, stalk_comap _ i]
    exact h₁.le_iff_map (stalk_mono (comap_mono _ hle) _) _ h₂

lemma exists_le_stalk_comap (f : Y ⟶ X) (hf : (I.comap f).IsCartier)
    {ι : Sort*} (J : ι → X.IdealSheafData) (h : (⨆ i, J i) = I) (y : Y) :
    ∃ i, (I.comap f).stalk y ≤ ((J i).comap f).stalk y := by
  apply (hf.principal y).le_of_iSup (fun i ↦ ((J i).comap f).stalk y)
  have e : (⨆ i, (J i).comap f) = I.comap f := by
    rw [← h]; exact (map_gc f).l_iSup.symm
  exact (stalk_iSup y (fun i ↦ (J i).comap f)).symm.trans (congrArg (stalk · y) e)

lemma covers_chartCondition {ι : Type u} (J : ι → X.IdealSheafData)
    (h : iSup J = I) :
    Covers (fun i ↦ chartCondition ((le_iSup J i).trans h.le)) :=
  fun _ f hf y ↦ exists_le_stalk_comap f hf J h y

namespace IsBlowup

/-- Chart open where the pullback is generated by a subideal. -/
def chart (h : I.IsBlowup p) (hle : K ≤ I) : Y.Opens :=
  (chartCondition hle).locus h.final.good

lemma mem_chart (h : I.IsBlowup p) (hle : K ≤ I) (y : Y) :
    y ∈ h.chart hle ↔ (I.comap p).stalk y ≤ (K.comap p).stalk y :=
  Iff.rfl

lemma mem_chart_image (h : I.IsBlowup p) (hle : K ≤ I) (i : Z ⟶ Y)
    {f : Z ⟶ X} (e : i ≫ p = f) (hf : (I.comap f).IsCartier) (z : Z) :
    i z ∈ h.chart hle ↔ (I.comap f).stalk z ≤ (K.comap f).stalk z :=
  (chartCondition hle).natural h.final.good hf i e z

lemma preimage_chart (h : I.IsBlowup p) (hle : K ≤ I)
    {q : W ⟶ Z} {g : Z ⟶ X} (h' : (I.comap g).IsBlowup q)
    (i : W ⟶ Y) (e : i ≫ p = q ≫ g) :
    i ⁻¹ᵁ h.chart hle = h'.chart (comap_mono g hle) := by
  ext w
  change i w ∈ h.chart hle ↔ _
  rw [h.mem_chart_image _ _ e, comap_comp, comap_comp]
  · rfl
  rw [comap_comp]
  exact h'.isCartier

lemma chart_isOpenCover (h : I.IsBlowup p) {ι : Type*} (J : ι → X.IdealSheafData)
    (hJ : iSup J = I) :
    TopologicalSpace.IsOpenCover (fun i ↦ h.chart ((le_iSup J i).trans hJ.le)) :=
  top_le_iff.mp fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    (exists_le_stalk_comap p h.isCartier J hJ y)

end IsBlowup

end AlgebraicGeometry.Scheme.IdealSheafData

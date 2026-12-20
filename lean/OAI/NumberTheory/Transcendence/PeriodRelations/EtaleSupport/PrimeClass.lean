module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Purity
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Local classes of primes

Extension of low-degree purity to arbitrary supports by localization.
Constructs supported classes of primes and proves the test
characterization.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {X Y Z : Scheme.{0}} {k : Type} [Field k] {r : ℕ}

section Geometry

open Scheme.IdealSheafData

lemma restrict_Spec (I : X.IdealSheafData) (j : Y ⟶ X) [IsOpenImmersion j] :
    ∃ (f : (I.comap j).subscheme ⟶ I.subscheme) (_ : IsOpenImmersion f),
      f ≫ I.subschemeι = (I.comap j).subschemeι ≫ j := by
  have w := subschemeMap_subschemeι (I.comap j) I j (le_map_iff_comap_le.mpr le_rfl)
  exact ⟨_, IsOpenImmersion.of_isPullback
    (isPullback_of_isClosedImmersion _ _ _ _ w.symm (by simp)) inferInstance, w⟩

lemma restrict_smooth (π : X ⟶ Sp k) (I : X.IdealSheafData)
    [Smooth (I.subschemeι ≫ π)] (j : Y ⟶ X) [IsOpenImmersion j] :
    Smooth ((I.comap j).subschemeι ≫ j ≫ π) := by
  obtain ⟨f,_,w⟩ := restrict_Spec I j
  rw [← Category.assoc, ← w, Category.assoc]
  infer_instance

variable (π : X ⟶ Sp k) [Smooth π]

lemma dimension_at_max (i : Y ⟶ X) [IsClosedImmersion i] {y : Y} (hm : IsMax y)
    (hy : (i ≫ π).SmoothAt y) (hr : Order.coheight (i y) = r) :
    π.rdim (i y) = (i ≫ π).rdim y + r := by
  apply (Nat.cast_inj (R := ℕ∞)).mp
  rw [π.rdim_eq, i.height_of_isClosedImmersion, hr, Nat.cast_add,
    hy.rdim_eq_of_isMax hm]

lemma good_open [PerfectField k] {S : Set X} (hS : IsClosed S) {x : X}
    (hx : Maximal (· ∈ S) x) (hr : Order.coheight x = r) :
    ∃ (U : X.Opens) (_ : x ∈ U) (I : U.toScheme.IdealSheafData),
      (I.support : Set U.toScheme) = U.ι ⁻¹' S ∧
      Smooth (I.subschemeι ≫ U.ι ≫ π) ∧
      Regular r (U.ι ≫ π) I := by
  let I := vanishingIdeal ⟨S,hS⟩
  let i := I.subschemeι
  have e : (I.support : Set X) = S := by simp [I]
  have ei : Set.range i = S := I.range_subschemeι.trans e
  obtain ⟨y,rfl⟩ := ei.ge hx.1
  have hm : IsMax y := fun z hz => i.le_iff_of_isPreimmersion.mp <|
    hx.2 (ei.le ⟨z,rfl⟩) (i.le_iff_of_isPreimmersion.mpr hz)
  have hy := (i ≫ π).smoothAt_of_isMax hm
  have g : ∀ᶠ z in nhds y, (i ≫ π).SmoothAt z ∧
      π.rdim (i z) = (i ≫ π).rdim z + r := by
    filter_upwards [hy.eventually, hy.eventually_rdim,
      (i.continuous.tendsto y).eventually (π.smoothAt _).eventually_rdim] with z hz h e'
    exact ⟨hz, by rw [e', h]; exact dimension_at_max π i hm hy hr⟩
  rw [i.isClosedEmbedding.isInducing.nhds_eq_comap] at g
  obtain ⟨T,hT,hs⟩ := Filter.mem_comap.mp g
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp hT
  let U : X.Opens := ⟨V,hVo⟩
  let J := I.comap U.ι
  obtain ⟨f,_,w⟩ := restrict_Spec I U.ι
  have wf : J.subschemeι ≫ U.ι ≫ π = f ≫ i ≫ π := (CategoryTheory.Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ π) w.symm).trans (Category.assoc _ _ _))
  have wf' (z : J.subscheme) : U.ι (J.subschemeι z) = i (f z) :=
    congrArg (fun a => a z) w.symm
  have h (z : J.subscheme) := hs (a := f z)
    (show i (f z) ∈ T from (wf' z) ▸ hV (J.subschemeι z).2)
  have : Smooth (J.subschemeι ≫ U.ι ≫ π) := by
    rw [wf, Scheme.Hom.smooth_iff_forall_smoothAt]
    exact fun z => (f.smoothAt z).comp (h z).1
  refine ⟨U,hxV,J,by rw [support_pull, e],this,Regular.of_smooth ?_⟩
  intro z
  rw [wf, (f.smoothAt z).rdim_comp (h z).1, U.ι.rdim_comp,
    U.ι.rdim_of_etale, f.rdim_of_etale, zero_add, zero_add, wf']
  exact (h z).2

lemma generic_maximal (x : X) : Maximal (· ∈ closure ({x} : Set X)) x :=
  ⟨subset_closure rfl, fun _ h _ => specializes_iff_mem_closure.mpr h⟩

lemma closure_preimage (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) :
    j ⁻¹' closure {j y} = closure {y} := by
  rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]

lemma generic_mem (j : Y ⟶ X) [IsOpenImmersion j] {x : X}
    (h : (j ⁻¹' closure {x}).Nonempty) :
    x ∈ Set.range j := by
  obtain ⟨y,hy⟩ := h
  exact (specializes_iff_mem_closure.mpr hy).mem_open
    j.isOpenEmbedding.isOpen_range ⟨y,rfl⟩

omit [Smooth π] in
lemma ideal_ext (I J : X.IdealSheafData) [Smooth (I.subschemeι ≫ π)]
    [Smooth (J.subschemeι ≫ π)] (h : (I.support : Set X) = J.support) :
    I = J := by
  have := Smooth.isReduced (I.subschemeι ≫ π)
  have := Smooth.isReduced (J.subschemeι ≫ π)
  exact (vanishingIdeal_support_of_reduced I).symm.trans
    ((congrArg vanishingIdeal (SetLike.coe_injective h)).trans (vanishingIdeal_support_of_reduced J))

lemma regular_prime (I : X.IdealSheafData)
    [Smooth (I.subschemeι ≫ π)] {x : X} (hx : Order.coheight x = r)
    (h : (I.support : Set X) = closure {x}) :
    Regular r π I := by
  have e := I.range_subschemeι.trans h
  obtain ⟨y,rfl⟩ := e.ge (subset_closure (Set.mem_singleton x))
  have h₁ (z) : I.subschemeι z ≤ I.subschemeι y :=
    specializes_iff_mem_closure.mpr (e.le ⟨z,rfl⟩)
  have h₂ (z) : z ≤ y := I.subschemeι.le_iff_of_isPreimmersion.mp (h₁ z)
  apply Regular.of_smooth
  intro z
  rw [← (π.smoothAt _).rdim_of_le (h₁ z),
    ← ((I.subschemeι ≫ π).smoothAt _).rdim_of_le (h₂ z)]
  exact dimension_at_max π _ (fun t _ => h₂ t) ((I.subschemeι ≫ π).smoothAt _) hx

lemma regular_patch (j : Y ⟶ X) [IsOpenImmersion j] {x : X}
    (hx : Order.coheight x = r)
    (I : Y.IdealSheafData) [Smooth (I.subschemeι ≫ j ≫ π)]
    (h : (I.support : Set Y) = j ⁻¹' closure {x}) :
    Regular r (j ≫ π) I := by
  intro y hy
  obtain ⟨z,rfl⟩ := generic_mem j ⟨y,h.le hy⟩
  exact regular_prime _ I ((coheight_eq_of_isOpenImmersion j).symm.trans hx)
    (h.trans (closure_preimage j z)) y hy

end Geometry

lemma localization_open (R : Type) [CommRing R] {S : Set X} (hS : IsClosed S)
    (j : Y ⟶ X) [IsOpenImmersion j] {T : Set Y} (h : j ⁻¹' S = T) :
    Cx.ShortExact (pullCx R (𝟙 X) (T := S \ Set.range j)
      (show S \ Set.range j ⊆ S from Set.sdiff_subset)) (pullCx R j h.le) :=
  localization R S j hS (fun _ _ => inferInstance) Set.sdiff_subset rfl h

lemma subsingleton_empty (R : Type) [CommRing R] (i : ℤ) :
    Subsingleton (H R (∅ : Set X) i) := by
  have h := partition R ∅ (fun _ : Empty => 𝟙 X) (fun _ => rfl)
    (fun _ h => h.elim) isClosed_empty (fun _ h => h.elim) i
  exact ⟨fun _ _ => h.1 (funext (fun a => a.elim))⟩

lemma maximal (π : X ⟶ Sp k) [Smooth π] {S : Set X} (h : S.Nonempty) :
    ∃ x, Maximal (· ∈ S) x := by
  obtain ⟨x,hx,hm⟩ := (wellFounded_lt.onFun (f := Order.coheight)).has_min S h
  refine ⟨x,hx,fun y hy hle => ?_⟩
  by_contra hn
  exact hm y hy (lt_of_lt_of_le ((ENat.lt_add_one_iff (π.coheight_lt_top y).ne).mpr le_rfl)
    (Order.coheight_add_one_le (hle.lt_of_not_ge hn)))

section

variable [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}] [IsAlgClosed k]
variable {n : ℕ} (z : KummerRoot n k) (π : X ⟶ Sp k) [Smooth π] [CompactSpace X]

local notation "R" => ZMod n

include z π

lemma vanishing {S : Set X} (hS : IsClosed S)
    (hr : ∀ x ∈ S, r ≤ Order.coheight x)
    {i : ℤ} (hi : i < 2*r) :
    Subsingleton (H R S i) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  suffices ∀ T : TopologicalSpace.Closeds X, (T : Set X) ⊆ S → Subsingleton (H R (T : Set X) i) from
    this ⟨_,hS⟩ (by exact Set.Subset.rfl)
  intro T
  refine wellFounded_lt.induction T
    (C := fun T : TopologicalSpace.Closeds X => (T : Set X) ⊆ S → Subsingleton (H R (T : Set X) i)) ?_
  clear T
  intro T ih hT
  rcases (T : Set X).eq_empty_or_nonempty with h|h
  · rw [h]
    exact subsingleton_empty ..
  obtain ⟨x,hx⟩ := maximal π h
  obtain ⟨d,hd⟩ : ∃ d : ℕ, Order.coheight x = d := ⟨_,(ENat.natCast_toNat (π.coheight_lt_top x).ne).symm⟩
  have : r ≤ d := by exact_mod_cast hd ▸ hr x (hT hx.1)
  obtain ⟨U,hU,I,e,_,reg⟩ := good_open π T.isClosed hx hd
  apply Cx.zero_of_exact_zero ((localization_open R T.isClosed U.ι e.symm).exact_mid i)
  · apply ih ⟨_, T.isClosed.sdiff U.ι.isOpenEmbedding.isOpen_range⟩ _ (Set.sdiff_subset.trans hT)
    exact lt_of_le_not_ge Set.sdiff_subset (fun g => (g hx.1).2 (U.range_ι.ge hU))
  · exact reg.vanishing z rfl (by omega)

variable {x : X} (hx : Order.coheight x = r)
include hx

lemma vanishing_prime {i : ℤ} (hi : i < 2*r) :
    Subsingleton (H R (closure {x}) i) :=
  vanishing z π isClosed_closure (fun _ h =>
    hx.ge.trans (Order.coheight_anti (specializes_iff_mem_closure.mpr h))) hi

lemma restriction_bij (j : Y ⟶ X) [IsOpenImmersion j] (hj : x ∈ Set.range j)
    {T : Set Y} (h : j ⁻¹' closure {x} = T) :
    Function.Bijective (pull («R» := R) (i := (2*r : ℤ)) j h.le) := by
  have g := localization_open R isClosed_closure j h
  have hd : ∀ y ∈ closure {x} \ Set.range j, ↑(r+1 : ℕ) ≤ Order.coheight y := by
    intro y hy
    rw [Nat.cast_add, Nat.cast_one, ← hx]
    exact Order.coheight_add_one_le (lt_of_le_not_ge (show y ≤ x from specializes_iff_mem_closure.mpr hy.1)
      (fun e : x ≤ y => hy.2 ((show y ⤳ x from e).mem_open j.isOpenEmbedding.isOpen_range hj)))
  exact ⟨Cx.inj_of_exact_zero (g.exact_mid _)
      (vanishing z π (isClosed_closure.sdiff j.isOpenEmbedding.isOpen_range) hd (by omega)),
    Cx.surj_of_exact_zero (g.exact_right rfl)
      (vanishing z π (isClosed_closure.sdiff j.isOpenEmbedding.isOpen_range) hd (by omega))⟩

/-- Agreement on a patch. -/
def Matches (v : H R (closure {x}) (2*r)) (j : Y ⟶ X) : Prop :=
  ∃ (I : Y.IdealSheafData) (_ : Smooth (I.subschemeι ≫ j ≫ π))
    (e : (I.support : Set Y) = j ⁻¹' closure {x}),
    pull j .rfl v = fundamental z (j ≫ π) r e

omit [Smooth π] [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}]
  [IsAlgClosed k] [CompactSpace X] hx in
lemma Matches.eq {v : H R (closure {x}) (2*r)} {j : Y ⟶ X} [IsOpenImmersion j]
    (h : Matches z π v j)
    (I : Y.IdealSheafData) [Smooth (I.subschemeι ≫ j ≫ π)]
    (e : (I.support : Set Y) = j ⁻¹' closure {x}) :
    pull j .rfl v = fundamental z (j ≫ π) r e := by
  obtain ⟨J,_,e',h⟩ := h
  obtain rfl := ideal_ext (j ≫ π) I J (e.trans e'.symm)
  exact h

omit [EtIntegralBC.{1}] [CompactSpace X] in
lemma Matches.restrict {v : H R (closure {x}) (2*r)} {j : Y ⟶ X} [IsOpenImmersion j]
    (h : Matches z π v j) (f : Z ⟶ Y) [IsOpenImmersion f] :
    Matches z π v (f ≫ j) := by
  obtain ⟨I,_,e,h⟩ := h
  have : Smooth ((I.comap f).subschemeι ≫ (f ≫ j) ≫ π) := by
    rw [Category.assoc]
    exact restrict_smooth _ _ _
  have e' : ((I.comap f).support : Set Z) = (f ≫ j) ⁻¹' closure {x} := by
    rw [support_pull, e]; rfl
  refine ⟨_,this,e',?_⟩
  rw [← pull_pull f j (show f ⁻¹' (j ⁻¹' closure {x}) ⊆ (f ≫ j) ⁻¹' closure {x} from .rfl) .rfl, h]
  exact (regular_patch π j hx I e).pull_fundamental z e f (Category.assoc ..).symm rfl
    (regular_patch π _ hx _ e') e' _

open Limits in
lemma Matches.unique {v w : H R (closure {x}) (2*r)}
    {i : Y ⟶ X} [IsOpenImmersion i] (hi : x ∈ Set.range i) (hv : Matches z π v i)
    {j : Z ⟶ X} [IsOpenImmersion j] (hj : x ∈ Set.range j) (hw : Matches z π w j) :
    v = w := by
  have hv' := hv.restrict z π hx (pullback.fst i j)
  obtain ⟨I,_,e,hw'⟩ := hw.restrict z π hx (pullback.snd i j)
  rw [pullback.condition] at hv'
  obtain ⟨t,rfl⟩ := hj
  have : t ∈ Set.range (pullback.snd i j) := by rw [Scheme.Pullback.range_snd]; exact hi
  obtain ⟨u,rfl⟩ := this
  apply (restriction_bij z π hx (pullback.snd i j ≫ j) ⟨u,rfl⟩ rfl).1
  exact (hv'.eq z π I e).trans hw'.symm

lemma Matches.pull_eq {v : H R (closure {x}) (2*r)}
    {i : Y ⟶ X} [IsOpenImmersion i] (hi : x ∈ Set.range i) (hv : Matches z π v i)
    (j : Z ⟶ X) [IsOpenImmersion j] (I : Z.IdealSheafData)
    [Smooth (I.subschemeι ≫ j ≫ π)] {S : Set Z} (hs : j ⁻¹' closure {x} = S)
    (e : (I.support : Set Z) = S) :
    pull j hs.le v = fundamental z (j ≫ π) r e := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · exact (subsingleton_empty R _).elim ..
  subst S
  have hj := generic_mem j h
  obtain ⟨w,hw⟩ := (restriction_bij z π hx j hj rfl).2 (fundamental z (j ≫ π) r e)
  obtain rfl := Matches.unique z π hx hi hv hj (w := w) ⟨I,inferInstance,e,hw⟩
  exact hw

lemma Matches.generator {v : H R (closure {x}) (2*r)}
    {i : Y ⟶ X} [IsOpenImmersion i] (hi : x ∈ Set.range i) (hv : Matches z π v i) :
    Function.Bijective (fun a : R => a • v) := by
  obtain ⟨I,_,e,eq⟩ := hv
  rw [← Function.Bijective.of_comp_iff' (restriction_bij z π hx i hi rfl)]
  simp only [Function.comp_def, map_smul, eq]
  apply (regular_patch π i hx I e).generator z e
  obtain ⟨y,rfl⟩ := hi
  rw [closure_preimage]
  exact isConnected_singleton.closure

end

lemma test_patch (π : X ⟶ Sp k) [Smooth π] [PerfectField k]
    {x : X} (hx : Order.coheight x = r) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ Set.range j)
      (I : U.IdealSheafData) (f : Fin r → Γ(U, ⊤)),
      Smooth (I.subschemeι ≫ j ≫ π) ∧
      (I.support : Set U) = j ⁻¹' closure {x} ∧ Cuts f I ∧ locus f = I.support := by
  obtain ⟨U,hU,I,e,_,reg⟩ := good_open π isClosed_closure (generic_maximal x) hx
  let y : U := ⟨x,hU⟩
  obtain ⟨V,hV,f,hf⟩ := reg.equations (x := y) (e.ge (show x ∈ closure {x} from subset_closure rfl))
  refine ⟨_, V.ι ≫ U.ι, inferInstance, ⟨⟨y,hV⟩,rfl⟩,_,f,?_,?_,hf,hf.locus_eq⟩
  · rw [Category.assoc]; exact restrict_smooth _ _ _
  · rw [support_pull,e]; rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open EtaleSupport

variable [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}]

namespace etale

variable {k : Type} [Field k] [IsAlgClosed k] {r n : ℕ}
  (z : KummerRoot n k) (X : SchFT k) [Smooth X.π]
  {x : X.X} (hx : Order.coheight x = r)

local notation "R" => ZMod n

include hx

lemma normalized_all :
    (∃! v, Normalized z X r x v) ∧
    ∃ (U : Scheme.{0}) (j : U ⟶ X.X) (_ : IsOpenImmersion j) (_ : x ∈ Set.range j),
      Matches z X.π (supported z X r x) j := by
  obtain ⟨U,i,_,hi,I,f,_,e,hf,hl⟩ := test_patch X.π hx
  obtain ⟨v,eq⟩ := (restriction_bij z X.π hx i hi rfl).2 (fundamental z (i ≫ X.π) r e)
  have hv : Matches z X.π v i := ⟨I,inferInstance,e,eq⟩
  have hn : Normalized z X r x v := by
    intro V j _ J _ e' g hg _
    rw [hv.pull_eq z X.π hx hi j J e'.symm rfl]
    exact (regular_patch X.π j hx J e').fundamental_eq_symbol z rfl hg
  have hu (w) (hw : Normalized z X r x w) : w = v := by
    apply (restriction_bij z X.π hx i hi e.symm).1
    rw [hw i I e f hf hl, hn i I e f hf hl]
  exact ⟨⟨v,hn,hu⟩, U,i,inferInstance,hi, by
    rwa [hu (supported z X r x) (Classical.epsilon_spec (show ∃ w, Normalized z X r x w from ⟨v,hn⟩))]⟩

lemma pull_supported {U : Scheme.{0}} (j : U ⟶ X.X) [IsOpenImmersion j]
    (I : U.IdealSheafData) [Smooth (I.subschemeι ≫ j ≫ X.π)]
    {S : Set U} (hs : j ⁻¹' closure {x} = S) (e : (I.support : Set U) = S) :
    EtaleSupport.pull j hs.le (supported z X r x) = fundamental z (j ≫ X.π) r e := by
  obtain ⟨_,_,_,hi,hv⟩ := (normalized_all z X hx).2
  exact hv.pull_eq z X.π hx hi j I hs e

lemma supported_eq (I : X.X.IdealSheafData) [Smooth (I.subschemeι ≫ X.π)]
    (e : (I.support : Set X.X) = closure {x}) :
    supported z X r x = fundamental z X.π r e := by
  have : Smooth (I.subschemeι ≫ 𝟙 _ ≫ X.π) := by rwa [Category.id_comp]
  have := pull_supported z X hx (𝟙 _) I rfl e
  erw [pull_id,Category.id_comp] at this
  exact this

end etale

theorem LocalEtaleClass.assemblyStep : LocalEtaleClass where
  existence z X _ r x hx := by
    obtain ⟨h,_,_,_,hi,hv⟩ := etale.normalized_all z X hx
    exact ⟨h,hv.generator z X.π hx hi,fun _ => vanishing_prime z X.π hx⟩
  patch X _ _ _ := test_patch X.π

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

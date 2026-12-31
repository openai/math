module

public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.LocalWeil.Class
import OAI.NumberTheory.Langlands.MotionDensity
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-!
# Local agreement of the Picard maps

At finite places the class maps must be given by the projections `toWeil`
and the local arithmetic class maps. This characterizes them by density.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open GlobalLanglandsGroup Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K]

theorem closed_subgroup_eq_top_of_frobs [PrimeDistribution K]
    (S : Subgroup (ZF K ι)) (hc : IsClosed (S : Set (ZF K ι)))
    (h : ∀ᶠ v in degreeOne F, frobs K ι v ⊆ S) :
    S = ⊤ := by
  have hd := (horizonHits_frobs (K := K) (ι := ι) h).dense_inv_mul_self
  apply top_unique
  intro x _
  refine closure_minimal ?_ hc (hd x)
  rintro _ ⟨y, hy, z, hz, rfl⟩
  obtain ⟨v, hv, hvy⟩ := mem_iUnion₂.mp hy
  obtain ⟨w, hw, hwz⟩ := mem_iUnion₂.mp hz
  exact S.mul_mem (S.inv_mem_iff.mp (hv hvy)) (hw hwz)

theorem eq_of_eqOn_frobs [PrimeDistribution K] {A : Type*}
    [Group A] [TopologicalSpace A] [T2Space A] {f g : ZF K ι →ₜ* A}
    (h : ∀ᶠ v in degreeOne F, EqOn f g (frobs K ι v)) :
    f = g := by
  have hs : f.toMonoidHom.eqLocus g.toMonoidHom = ⊤ :=
    closed_subgroup_eq_top_of_frobs _ (isClosed_eq f.continuous g.continuous) h
  ext x
  exact show x ∈ f.toMonoidHom.eqLocus g.toMonoidHom from hs.symm ▸ trivial

open _root_.Topology

theorem lift_of_frobs [PrimeDistribution K] {A B : Type*}
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →ₜ* B) (hφ : IsClosedEmbedding φ) (f : ZF K ι →ₜ* B)
    (h : ∀ᶠ v in degreeOne F, MapsTo f (frobs K ι v) (range φ)) :
    ∃ g : ZF K ι →ₜ* A, ∀ z, φ (g z) = f z := by
  let S := φ.toMonoidHom.range.comap f.toMonoidHom
  have hs : S = ⊤ :=
    closed_subgroup_eq_top_of_frobs S (hφ.isClosed_range.preimage f.continuous) h
  have hr : range f ⊆ range φ := by
    rintro _ ⟨z, rfl⟩
    exact show z ∈ S from hs.symm ▸ trivial
  exact ⟨_, ContinuousMonoidHom.liftAlong_apply φ f hφ.isEmbedding hr⟩

theorem lift_family_of_frobs [PrimeDistribution K] {A T I C : Type*}
    [Group A] [TopologicalSpace A]
    [Group T] [TopologicalSpace T] [T2Space T]
    [Group C] [TopologicalSpace C] [T2Space C]
    (s : A →ₜ* T) (hs : IsProperMap s) (η : I → A →ₜ* C)
    (he : ∀ x y, s x = s y → (∀ i, η i x = η i y) → x = y)
    (t : ZF K ι →ₜ* T) (f : I → ZF K ι →ₜ* C)
    (h : ∀ᶠ v in degreeOne F, ∀ z ∈ frobs K ι v,
      ∃ a, s a = t z ∧ ∀ i, η i a = f i z) :
    ∃ g : ZF K ι →ₜ* A, ∀ z, s (g z) = t z ∧ ∀ i, η i (g z) = f i z := by
  let φ : A →ₜ* T × (I → C) :=
    s.prod ⟨MonoidHom.pi fun i => (η i).toMonoidHom, continuous_pi fun i => (η i).continuous⟩
  let F' : ZF K ι →ₜ* T × (I → C) :=
    t.prod ⟨MonoidHom.pi fun i => (f i).toMonoidHom, continuous_pi fun i => (f i).continuous⟩
  have hφ : IsClosedEmbedding φ := by
    rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
    refine ⟨φ.continuous, fun x y h => ?_, ?_⟩
    · exact he x y (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))
    · exact (isProperMap_of_comp_of_t2 φ.continuous continuous_fst hs).isClosedMap
  obtain ⟨g, hg⟩ := lift_of_frobs φ hφ F' (h.mono fun v hv z hz => by
    obtain ⟨a, hs, ha⟩ := hv z hz; exact ⟨a, Prod.ext hs (funext ha)⟩)
  exact ⟨g, fun z => ⟨congrArg Prod.fst (hg z), congrFun (congrArg Prod.snd (hg z))⟩⟩

theorem exists_prolong_of_mem_placeSlice {v : FinPlace F} {t} {z : ZF K ι}
    (hz : z ∈ placeSlice K ι v t) :
    ∃ Q : Prolong K ι v, z ∈ Q.D := by
  obtain ⟨-, x, hx, hd⟩ := hz
  obtain ⟨Q, rfl⟩ := Prolong.exists_pt ι v x hx
  exact ⟨Q, hd⟩

theorem eq_of_eqOn_prolong [PrimeDistribution K] {A : Type*}
    [Group A] [TopologicalSpace A] [T2Space A] {f g : ZF K ι →ₜ* A}
    (h : ∀ (v : FinPlace F) (Q : Prolong K ι v) (z : Q.D), f z = g z) :
    f = g := by
  refine eq_of_eqOn_frobs (Filter.Eventually.of_forall fun v z hz => ?_)
  obtain ⟨Q, hQ⟩ := exists_prolong_of_mem_placeSlice hz
  exact h v Q ⟨z, hQ⟩

variable [StabProjection K]

/-- The canonical map on a finite-place stabilizer to idèle classes. -/
def Prolong.locClass {v : FinPlace F} (Q : Prolong K ι v) : Q.D →ₜ* IdeleClass F :=
  (IdeleClass.single v).comp ((LocalWeil.classArith _).comp Q.toWeil)

theorem Prolong.locClass_apply {v : FinPlace F} (Q : Prolong K ι v) (z : Q.D) :
    Q.locClass z = IdeleClass.single v (LocalWeil.classArith _ (Q.toWeil z)) := rfl

variable {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]

/-- Realization of a given homomorphism on idèle classes. In particular
we use this for unitary Hecke characters. -/
def PicardRealizes (η : IdeleClass F →ₜ* A) (f : ZF K ι →ₜ* A) : Prop :=
  ∀ ⦃v : FinPlace F⦄ (Q : Prolong K ι v) (z : Q.D), f z = η (Q.locClass z)

theorem PicardRealizes.unique [PrimeDistribution K] [T2Space A]
    {η : IdeleClass F →ₜ* A} {f g : ZF K ι →ₜ* A}
    (hf : PicardRealizes η f) (hg : PicardRealizes η g) :
    f = g :=
  eq_of_eqOn_prolong fun _ Q z => (hf Q z).trans (hg Q z).symm

theorem PicardRealizes.comp {η : IdeleClass F →ₜ* A} {f : ZF K ι →ₜ* A}
    (hf : PicardRealizes η f) (g : A →ₜ* B) :
    PicardRealizes (g.comp η) (g.comp f) :=
  fun _ Q z => congrArg g (hf Q z)

/-- The required local compatibility of an idelic map. -/
def IsPicardMap (f : ZF K ι →ₜ* IdeleClass F) : Prop :=
  PicardRealizes (ContinuousMonoidHom.id _) f

theorem IsPicardMap.apply {f : ZF K ι →ₜ* IdeleClass F} (hf : IsPicardMap f)
    {v : FinPlace F} (Q : Prolong K ι v) (z : Q.D) :
    f z = Q.locClass z :=
  hf Q z

theorem IsPicardMap.unique [PrimeDistribution K] {f g : ZF K ι →ₜ* IdeleClass F}
    (hf : IsPicardMap f) (hg : IsPicardMap g) :
    f = g :=
  PicardRealizes.unique hf hg

theorem IsPicardMap.comp {f : ZF K ι →ₜ* IdeleClass F} (hf : IsPicardMap f)
    (η : IdeleClass F →ₜ* A) :
    PicardRealizes η (η.comp f) :=
  PicardRealizes.comp hf η

variable (K) [HasPicard K]

/-- Local compatibility at all fields. -/
class PicardLoc : Prop where
  isPicardMap {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    IsPicardMap (picard K ι)

variable {K}

theorem Prolong.picard_apply [PicardLoc K] {v : FinPlace F} (Q : Prolong K ι v) (z : Q.D) :
    picard K ι z = Q.locClass z :=
  (PicardLoc.isPicardMap ι).apply Q z

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Conjugate
public import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf

/-!
# Antiholomorphic pullback on holomorphic rings and sheaves

The pullback includes conjugation so as to land in holomorphic functions again.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence
namespace Analytic
namespace HolRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]
  {ι : Type} [Fintype ι]

/-- Conjugate operation. -/
def conjOp {ι : Type*} (p : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ := conj (p (fun i => conj (z i)))

@[simp] theorem conjOp_conjOp {ι : Type*} (p : (ι → ℂ) → ℂ) : conjOp (conjOp p) = p := by
  funext
  simp [conjOp]

theorem analyticAt_conjOp {p : (ι → ℂ) → ℂ} {x : ι → ℂ} (h : AnalyticAt ℂ p x) :
    AnalyticAt ℂ (conjOp p) (fun i => conj (x i)) := by
  have hs : HolAt p (star (star x)) := by rw [star_star]; exact holAt_iff.mpr h
  exact (antiAt_conj.comp (hs.comp_anti antiAt_star)).analyticAt

/-- Ring homomorphism conjugating values and holomorphic operations. -/
structure IsAntiHom (φ : A →+* B) : Prop where
  value_apply (x : A) : value (φ x) = conj (value x)
  map_op {ι : Type} [Fintype ι] (p : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op p v) = op (conjOp p) (fun i => φ (v i))

variable {φ : A →+* B} {ψ : B →+* C}

theorem IsAntiHom.commutes (h : IsAntiHom φ) (c : ℂ) :
    φ (algebraMap ℂ A c) = algebraMap ℂ B (conj c) := by
  have e : conjOp (fun _ : Unit → ℂ => c) = fun _ => conj c := rfl
  simpa only [e, op_const] using h.map_op (fun _ => c) (fun _ : Unit => 0)

theorem IsAntiHom.comp (hψ : IsAntiHom ψ) (hφ : IsAntiHom φ) : IsHom (ψ.comp φ) where
  value_apply x := by simp [hψ.value_apply, hφ.value_apply]
  map_op p v := by simp only [RingHom.comp_apply, hφ.map_op, hψ.map_op, conjOp_conjOp]

theorem IsAntiHom.comp_hol (hψ : IsAntiHom ψ) (hφ : IsHom φ) : IsAntiHom (ψ.comp φ) where
  value_apply x := by simp [hψ.value_apply, hφ.value_apply]
  map_op p v := by simp only [RingHom.comp_apply, hφ.map_op, hψ.map_op]

theorem IsHom.comp_anti (hψ : IsHom ψ) (hφ : IsAntiHom φ) : IsAntiHom (ψ.comp φ) where
  value_apply x := by simp [hψ.value_apply, hφ.value_apply]
  map_op p v := by simp only [RingHom.comp_apply, hφ.map_op, hψ.map_op]

end HolRing

open HolRing

namespace HolOs

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
  [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
  {x : X}

def antiPre {s : X → Y} (hs : AntiAt s x) :
    (holFamily (s x)).allowed →+* (holFamily x).allowed where
  toFun g := ⟨fun z => conj (g.1 (s z)),
    antiAt_conj.comp ((show HolAt g.1 (s x) from g.2).comp_anti hs)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add conj _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul conj _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero conj)
  map_one' := Subtype.ext (funext fun _ => map_one conj)

/-- Conjugated pullback on germs. -/
def antiPull (s : X → Y) (hs : AntiAt s x) : HolOs (s x) →+* HolOs x :=
  Ideal.Quotient.lift _ ((holFamily x).germ.toRingHom.comp (antiPre hs)) (fun g hg =>
    ((holFamily x).germ_eq_iff.mpr (show (antiPre hs g).1 =ᶠ[𝓝 x] (0 : (holFamily x).allowed).1 from
      (hs.continuousAt.tendsto.eventually hg).mono fun _ h =>
        (congrArg conj h).trans (map_zero conj))).trans (map_zero (holFamily x).germ))

theorem antiPull_holGerm (s : X → Y) (hs : AntiAt s x)
    {p : Y → ℂ} (hp : HolAt p (s x)) :
    antiPull s hs (holGerm (s x) p) = holGerm x (conj ∘ p ∘ s) := by
  rw [holGerm_of_holAt hp, holGerm_of_holAt (antiAt_conj.comp (hp.comp_anti hs))]
  rfl

theorem rep_antiPull (s : X → Y) (hs : AntiAt s x) (a : HolOs (s x)) :
    (antiPull s hs a).rep =ᶠ[𝓝 x] conj ∘ a.rep ∘ s := by
  apply (holGerm_eq_iff (holAt_rep _) (antiAt_conj.comp (a.holAt_rep.comp_anti hs))).mp
  rw [← antiPull_holGerm _ hs a.holAt_rep, holGerm_rep, holGerm_rep]

@[simp] theorem value_antiPull (s : X → Y) (hs : AntiAt s x) (a : HolOs (s x)) :
    value (antiPull s hs a) = conj (value a) := by
  simpa using (rep_antiPull s hs a).self_of_nhds

theorem antiPull_isAntiHom (s : X → Y) (hs : AntiAt s x) : IsAntiHom (antiPull s hs) where
  value_apply := value_antiPull _ _
  map_op := by
    intro ι _ p v
    by_cases hp : AnalyticAt ℂ p (value ∘ v)
    · have hp' : AnalyticAt ℂ (conjOp p) (value ∘ fun i => antiPull s hs (v i)) := by
        simpa [Function.comp_def] using analyticAt_conjOp hp
      refine ext_rep ((rep_antiPull s hs (op p v)).trans
        (EventuallyEq.trans ?_ (rep_op _ _ hp').symm))
      filter_upwards [hs.continuousAt.tendsto.eventually (rep_op v p hp),
        eventually_all.mpr (fun i => rep_antiPull s hs (v i))] with z hz h
      simp [conjOp, hz, h]
    · rw [op_undefined hp, map_zero, op_undefined]
      exact fun hp' => hp (by simpa [Function.comp_def] using analyticAt_conjOp hp')

theorem pull_anti_comp (s : X → Y) (hs : AntiAt s x)
    (t : Y → Z) (ht : AntiAt t (s x)) (a : HolOs (t (s x))) :
    pull (t ∘ s) (ht.comp hs) a = antiPull s hs (antiPull t ht a) := by
  apply ext_rep
  refine (rep_pull _ _ _).trans (EventuallyEq.trans ?_ (rep_antiPull _ _ _).symm)
  filter_upwards [hs.continuousAt.tendsto.eventually (rep_antiPull t ht a)] with z h
  simp [h]

theorem antiPull_comp_hol (s : X → Y) (hs : HolAt s x)
    (t : Y → Z) (ht : AntiAt t (s x)) (a : HolOs (t (s x))) :
    antiPull (t ∘ s) (ht.comp_hol hs) a = pull s hs (antiPull t ht a) := by
  apply ext_rep
  refine (rep_antiPull _ _ _).trans ?_
  refine EventuallyEq.trans ?_ (rep_pull _ _ _).symm
  exact ((rep_antiPull t ht a).comp_tendsto hs.continuousAt.tendsto).symm

theorem antiPull_comp_anti (s : X → Y) (hs : AntiAt s x)
    (t : Y → Z) (ht : HolAt t (s x)) (a : HolOs (t (s x))) :
    antiPull (t ∘ s) (ht.comp_anti hs) a = antiPull s hs (pull t ht a) := by
  apply ext_rep
  refine (rep_antiPull _ _ _).trans ?_
  refine EventuallyEq.trans ?_ (rep_antiPull _ _ _).symm
  exact (((rep_pull t ht a).comp_tendsto hs.continuousAt.tendsto).fun_comp conj).symm

def antiPull' (s : X → Y) (hs : AntiAt s x) {y : Y} (e : s x = y) : HolOs y →+* HolOs x :=
  e ▸ antiPull s hs

theorem antiPull'_holGerm (s : X → Y) (hs : AntiAt s x) {y : Y} (e : s x = y)
    {p : Y → ℂ} (hp : HolAt p y) :
    antiPull' s hs e (holGerm y p) = holGerm x (conj ∘ p ∘ s) := by
  subst y
  exact antiPull_holGerm _ _ hp

theorem rep_antiPull' (s : X → Y) (hs : AntiAt s x) {y : Y} (e : s x = y) (a : HolOs y) :
    (antiPull' s hs e a).rep =ᶠ[𝓝 x] conj ∘ a.rep ∘ s := by
  subst y
  exact rep_antiPull _ _ _

theorem antiPull'_isAntiHom (s : X → Y) (hs : AntiAt s x) {y : Y} (e : s x = y) :
    IsAntiHom (antiPull' s hs e) := by
  subst y
  exact antiPull_isAntiHom _ _

theorem antiPull'_left_inv {s : X → Y} (hs : AntiAt s x) {y : Y} (e : s x = y)
    {t : Y → X} (ht : AntiAt t y) (d : t y = x) (h : t ∘ s =ᶠ[𝓝 x] id)
    (a : HolOs x) : antiPull' s hs e (antiPull' t ht d a) = a := by
  subst y
  refine ext_rep ((rep_antiPull' _ _ _ _).trans ?_)
  filter_upwards [hs.continuousAt.tendsto.eventually (rep_antiPull' t ht d a), h] with z hz he
  simp only [Function.comp_apply, hz, RingHomCompTriple.comp_apply]
  exact congrArg a.rep he

theorem bijective_antiPull (e : X ≃ₜ Y) (h : AntiAt e x) (h' : AntiAt e.symm (e x)) :
    Function.Bijective (antiPull e h) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨antiPull' e.symm h' (e.symm_apply_apply x), ?_, ?_⟩
  · exact antiPull'_left_inv h' _ h rfl (.of_forall e.apply_symm_apply)
  · exact antiPull'_left_inv h rfl h' _ (.of_forall e.symm_apply_apply)

end HolOs
end Analytic

open Analytic HolRing

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def RingSh.Map.IsAnti {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
    [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)]
    [∀ y : Y, Algebra ℂ (S y)] [∀ y : Y, HolRing (S y)]
    {f : Geom (TopSite X) (TopSite Y)} (φ : RingSh.Map f S R) : Prop :=
  ∀ x : X, HolRing.IsAntiHom (φ x)

namespace Analytic.HolSheaf

variable [Plots X] [Plots Y] [Plots Z]

/-- Sheaf pullback along an antiholomorphic map. -/
def antiMap (f : C(X, Y)) (hf : ∀ x, AntiAt f x) :
    RingSh.Map (TopSite.map f) (HolSheaf Y) (HolSheaf X) where
  stalk x := HolOs.antiPull f (hf x)
  good := by
    apply Sheets.map_pull_iff.mpr
    intro x s hs
    apply regAt_iff.mpr
    obtain ⟨g,hg,eg⟩ := regAt_iff.mp hs
    refine ⟨_, antiAt_conj.comp (hg.comp_anti (hf x)), ?_⟩
    filter_upwards [(f.continuousAt x).tendsto.eventually (hg.eventually.and eg)] with y hy
    rw [← hy.2]
    exact (HolOs.antiPull_holGerm f (hf y) hy.1).symm

theorem antiMap_stalk (f : C(X, Y)) (hf : ∀ x, AntiAt f x) (x : X) :
    (antiMap f hf).stalk x = HolOs.antiPull f (hf x) := rfl

theorem antiMap_stalk' (f : C(X, Y)) (hf : ∀ x, AntiAt f x) (x : X) (y : Y) (e : f x = y) :
    (antiMap f hf).stalk' x y e = HolOs.antiPull' f (hf x) e := by subst y; rfl

theorem antiMap_isAnti (f : C(X, Y)) (hf : ∀ x, AntiAt f x) : (antiMap f hf).IsAnti :=
  fun _ => HolOs.antiPull_isAntiHom _ _

theorem map_anti_comp (f : C(X, Y)) (hf : ∀ x, AntiAt f x)
    (g : C(Y, Z)) (hg : ∀ y, AntiAt g y) :
    (map (g.comp f) (fun x => (hg _).comp (hf x))).castBase (TopSite.map_comp g f) =
      (antiMap f hf).comp (antiMap g hg) := by
  apply RingSh.Map.ext_raw
  intro s
  rw [RingSh.Map.castBase_rawMap]
  funext x
  exact HolOs.pull_anti_comp _ (hf x) _ (hg _) _

theorem antiMap_comp_anti (f : C(X, Y)) (hf : ∀ x, AntiAt f x)
    (g : C(Y, Z)) (hg : ∀ y, HolAt g y) :
    (antiMap (g.comp f) (fun x => (hg _).comp_anti (hf x))).castBase (TopSite.map_comp g f) =
      (antiMap f hf).comp (map g hg) := by
  apply RingSh.Map.ext_raw
  intro s
  rw [RingSh.Map.castBase_rawMap]
  funext x
  exact HolOs.antiPull_comp_anti _ (hf x) _ (hg _) _

theorem antiMap_comp_hol (f : C(X, Y)) (hf : ∀ x, HolAt f x)
    (g : C(Y, Z)) (hg : ∀ y, AntiAt g y) :
    (antiMap (g.comp f) (fun x => (hg _).comp_hol (hf x))).castBase (TopSite.map_comp g f) =
      (map f hf).comp (antiMap g hg) := by
  apply RingSh.Map.ext_raw
  intro s
  rw [RingSh.Map.castBase_rawMap]
  funext x
  exact HolOs.antiPull_comp_hol _ (hf x) _ (hg _) _

end Analytic.HolSheaf
end OAI.NumberTheory.Transcendence

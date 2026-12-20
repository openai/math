module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Profiles

/-!
# Spectral excision

For proper excision, compute defect once (for both squares in the proof).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

variable {k : Type} [Field k] {A B C D : SchFT k}

section
variable {R : Type} [CommRing R] (H : Coh.{u} k R)

abbrev pairPull (f : B ⟶ D) (g : C ⟶ D) (i) :=
  (H.pull f i).prod (H.pull g i)

abbrev diffPull (u : A ⟶ B) (v : A ⟶ C) (i) :=
  (H.pull u i).coprod (-H.pull v i)

/-- Proper-excision LES (equivariant for each compatible endomorphism
of the square). -/
class Excise : Prop where
  les {A B C D : SchFT k}
    [IsProjective A.π] [IsProjective B.π] [IsProjective C.π] [IsProjective D.π]
    {u : A ⟶ B} {v : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D}
    (pb : IsPullback u.hom v.hom f.hom g.hom)
    (exc : IsProperExcision f.hom g.hom)
    {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C} {d : D ⟶ D}
    (hu : a ≫ u = u ≫ b) (hv : a ≫ v = v ≫ c)
    (hf : b ≫ f = f ≫ d) (hg : c ≫ g = g ≫ d)
    {i j : ℤ} (h : i+1=j) :
    Exact (pairPull H f g i) (diffPull H u v i) ∧
    ∃ δ : H.g A i →ₗ[R] H.g D j,
      Exact (diffPull H u v i) δ ∧ Exact δ (pairPull H f g j) ∧
      δ ∘ₗ H.pull a i = H.pull d j ∘ₗ δ

end

section SpecImage
variable {U V W : Type u}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  {a : Module.End ℂ U} {b : Module.End ℂ V} {c : Module.End ℂ W}
  {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}

def imageOp (hf : f ∘ₗ a = b ∘ₗ f) : Module.End ℂ (LinearMap.range f) :=
  b.restrict (fun _ ⟨x,e⟩ => ⟨a x,(DFunLike.congr_fun hf x).trans (congrArg b e)⟩)

lemma spec_split [Module.Finite ℂ V] (hf : f ∘ₗ a = b ∘ₗ f) (hg : g ∘ₗ b = c ∘ₗ g) (ex : Exact f g) :
    specCycle b = specCycle (imageOp hf) + specCycle (imageOp hg) := by
  refine specCycle_exact (LinearMap.range f).subtype_injective g.surjective_rangeRestrict
    (fun x => ?_) rfl (LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hg x))
  rw [Subtype.ext_iff]
  refine (ex x).trans ⟨fun h => ⟨⟨x,h⟩,rfl⟩,?_⟩
  rintro ⟨⟨_,h⟩,rfl⟩
  exact h

lemma spec_split_inj [Module.Finite ℂ U]
    (hf : f ∘ₗ a = b ∘ₗ f) (hi : Injective f) :
    specCycle a = specCycle (imageOp hf) := by
  refine specCycle_of_bijective ⟨?_,f.surjective_rangeRestrict⟩
    (LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hf x))
  exact fun x y h => hi (congrArg Subtype.val h)

end SpecImage

open Filter

attribute [local instance] FrobeniusProfile.finite

variable (H : Coh.{u} k ℂ) [FrobeniusProfile H] [Excise H]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [FFAlg k]

lemma view_excision
    [IsProjective A.π] [IsProjective B.π] [IsProjective C.π] [IsProjective D.π]
    {u : A ⟶ B} {v : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D}
    (pb : IsPullback u.hom v.hom f.hom g.hom)
    (exc : IsProperExcision f.hom g.hom) :
    ∀ᶠ n in highly, ∃ E : Profile,
      view H p A n + view H p D n =
        view H p B n + view H p C n + echo (p^n) E ∧
      (∀ i, 0 ≤ pc i E) ∧ (∀ i, pc i E ≤ pc i (view H p A n)) ∧
      ∀ i, Injective (pairPull H f g (i+1)) → pc i E = 0 := by
  filter_upwards [highFrob_nat p u, highFrob_nat p v, highFrob_nat p f, highFrob_nat p g]
    with n hu hv hf hg
  let F (X : SchFT k) := H.pull (highFrob p X n)
  let G (i) := (F B i).prodMap (F C i)
  have hP (i) : pairPull H f g i ∘ₗ F D i = G i ∘ₗ pairPull H f g i :=
    LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun (intertwine H hf i) x)
      (DFunLike.congr_fun (intertwine H hg i) x)
  have hL (i) : diffPull H u v i ∘ₗ G i = F A i ∘ₗ diffPull H u v i := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change _ + - (H.pull v i ∘ₗ F C i) y = F A i (_ + - _)
    rw [map_add,map_neg]
    exact congrArg₂ (· + - ·)
      (DFunLike.congr_fun (intertwine H hu i) x)
      (DFunLike.congr_fun (intertwine H hv i) y)
  let P (i) := specCycle (imageOp (hP i))
  let L (i) := specCycle (imageOp (hL i))
  let e (i) := specCycle (F A i) - L i
  have mid (i) : specCycle (F B i) + specCycle (F C i) = P i + L i := by
    rw [← specCycle_prod]
    exact spec_split (hP i) (hL i) (Excise.les pb exc hu hv hf hg rfl).1
  have adj {i j} (h : i+1=j) : 0 ≤ e i ∧ specCycle (F D j) = e i + P j := by
    obtain ⟨-,δ,h₁,h₂,hd⟩ := Excise.les (H:=H) pb exc hu hv hf hg h
    rw [show e i = specCycle (imageOp hd) by
      unfold e L
      rw [spec_split (hL i) hd h₁, add_sub_cancel_left]]
    exact ⟨specCycle_nonneg _,spec_split hd (hP j) h₂⟩
  let s (i) := eAtom (amp (p^n) i)⁻¹
  have lo (i) : 0 ≤ s i * e i := mul_nonneg (eAtom_nonneg _) (adj rfl).1
  have up (i) : s i * e i ≤ pc i (view H p A n) := by
    rw [spectrum]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (specCycle_nonneg _)) (eAtom_nonneg _)
  let E := ∑ i ∈ degrees H A, stamp i (s i * e i)
  have w (i) : pc i E = s i * e i := by
    simp only [E,map_sum,pc_stamp,Finset.sum_ite_eq]
    split
    · rfl
    rename_i hi
    exact le_antisymm (lo i) ((up i).trans_eq (spectrum_zero _ _ _ (off H hi)))
  refine ⟨E,?_,fun i => w i ▸ lo i,fun i => w i ▸ up i,?_⟩
  · apply pc_ext
    intro i
    rw [map_add,map_add,map_add,echo_pc,w,w,spectrum,spectrum,spectrum,spectrum]
    change s i * specCycle (F A i) + s i * specCycle (F D i) =
      s i * specCycle (F B i) + s i * specCycle (F C i) +
        (s i * e i + s (i-1) * e (i-1) * s 1)
    have eq : s (i-1) * s 1 = s i := by
      unfold s; rw [← map_mul, ← mul_inv, ← Deep.Weil.amp_add, sub_add_cancel]
    rw [mul_right_comm _ _ (s 1),eq,(adj (sub_add_cancel i 1)).2]
    simp only [← mul_add, mid]
    congr 1
    unfold e; abel
  · intro i hi
    have h : e i + P (i+1) = P (i+1) :=
      (adj rfl).2.symm.trans (spec_split_inj (hP _) hi)
    rw [w, show e i = 0 from add_right_cancel (h.trans (zero_add _).symm),mul_zero]

module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky.Liability
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Copies indexed by a finite set -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
open _root_.CategoryTheory Limits Flight Pair
open scoped ZeroObject

variable {I : Type}
variable {C D : TriCat.{0}} {ι : Type}

structure Copies {A : Type} [SmallCategory A] [Preadditive A] (B : A) (t : Finset I) where
  V : A
  put : I → (B ⟶ V)
  get : I → (V ⟶ B)
  self : ∀ i ∈ t, put i ≫ get i = 𝟙 B
  cross : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → put i ≫ get j = 0
  sum : ∑ i ∈ t, get i ≫ put i = 𝟙 V


namespace Copies
variable {A : Type} [SmallCategory A] [Preadditive A] {B : A} {t : Finset I}
variable (v : Copies B t)

lemma joint {Z : A} (f g : v.V ⟶ Z) (e : ∀ i ∈ t, v.put i ≫ f = v.put i ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← v.sum,
      Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i hi => by rw [Category.assoc, Category.assoc,e i hi]

def desc {Z : A} (q : I → (B ⟶ Z)) : v.V ⟶ Z :=
  ∑ i ∈ t, v.get i ≫ q i

lemma put_desc {Z : A} (q : I → (B ⟶ Z)) (i : I) (hi : i ∈ t) :
    v.put i ≫ v.desc q = q i := by
  rw [desc,Preadditive.comp_sum,Finset.sum_eq_single_of_mem i hi,
      ← Category.assoc,v.self i hi,Category.id_comp]
  intro j hj n
  rw [← Category.assoc,v.cross i hi j hj (Ne.symm n),zero_comp]

abbrev map {A' : Type} [SmallCategory A'] [Preadditive A']
    (F : A ⥤ A') [F.Additive] : Copies (F.obj B) t where
  V := F.obj v.V
  put i := F.map (v.put i)
  get i := F.map (v.get i)
  self i hi := by rw [← F.map_comp,v.self i hi,F.map_id]
  cross i hi j hj n := by rw [← F.map_comp,v.cross i hi j hj n,F.map_zero]
  sum := by simp only [← F.map_comp, ← F.map_sum,v.sum,F.map_id]
end Copies

variable {E : Ac.{0}} [Abel E] [Measured E]

lemma copies {s : Sky ι D E} {a : ι → ℚ} {F : C ⥤ D}
    (p : s.Path F) {B : C} (l : s.Lit a (F.obj B)) (t : Finset I) :
    ∃ v : Copies B t, s.Lit a (F.obj v.V) := by
  classical
  induction t using Finset.induction with
  | empty =>
    refine ⟨⟨0,fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩, ?_⟩
    intro x _ j _
    have h := p.exact.isZero (isZero_zero _)
    have z : IsZero (D.shift (F.obj 0) j) :=
      TriCat.shift_ind (p := fun n => IsZero (D.shift (F.obj 0) n))
        (by simpa) (fun n => (D.susp_shift _ n).isZero_iff.symm) _
    exact (s.test x).map_isZero (z.eq_of_src _ _)
  | @insert k t hk ih =>
    obtain ⟨v,hl⟩ := ih
    let u (i : I) : B ⟶ B ⊞ v.V := if i = k then biprod.inl else v.put i ≫ biprod.inr
    let d (i : I) : B ⊞ v.V ⟶ B := if i = k then biprod.fst else biprod.snd ≫ v.get i
    have n (i) (hi : i ∈ t) : i ≠ k := by rintro rfl; contradiction
    have a₁ : ∀ i ∈ insert k t, u i ≫ d i = 𝟙 _ := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · simp [u,d]
      · simp [u,d,n _ h,v.self _ h]

    have a₂ : ∀ i ∈ insert k t, ∀ j ∈ insert k t, i ≠ j → u i ≫ d j = 0 := by
      intro i hi j hj ne
      rcases Finset.mem_insert.mp hi with rfl|h <;> rcases Finset.mem_insert.mp hj with rfl|h'
      · contradiction
      · simp [u,d,n _ h']
      · simp [u,d,n _ h]
      · simp [u,d,n _ h,n _ h',v.cross i h j h' ne]
    have a₃ : ∑ i ∈ insert k t, d i ≫ u i = 𝟙 _ := by
      rw [Finset.sum_insert hk,← biprod.total]
      apply congrArg₂ (· + ·)
      · simp [d,u]
      · calc
          _ = biprod.snd ≫ (∑ i ∈ t, v.get i ≫ v.put i) ≫ biprod.inr := by
            rw [Preadditive.sum_comp,Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun i hi => by simp [d,u,n _ hi]
          _ = _ := by rw [v.sum,Category.id_comp]
    refine ⟨⟨_,u,d,a₁,a₂,a₃⟩, ?_⟩
    intro x h j e
    exact (p.cohom x).obs_zero_mid ((C.biprod_tri ..).ext.map p.exact) (l h e) (hl h e)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle

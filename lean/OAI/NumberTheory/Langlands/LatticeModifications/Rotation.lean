module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Classes

/-! # Rotation of marked chains and classes -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

namespace marked
open chain

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
variable {u v w : List (Step n E)} {A : CommAlgCat.{0} k}

def cast (p k σ) [Fact (Nat.Prime p)] [CommRing k] [ZeroCast k p] [PerfectRing k p]
    (e : u = v) : marked p k σ u ⟶ marked p k σ v :=
  eqToHom (congrArg _ e)

lemma cast_v (e : u = v) (x : marked p k σ u A) (i : ℕ) :
    ((cast p k σ e).app x).val.v i = x.val.v i := by
  subst e; rfl

variable (p k σ u v) in
def rotateChain : marked p k σ (u ++ v) ⟶ chain p k (v.map (Step.map σ) ++ u) :=
  append (forget .. ≫ right .. ≫ F p k 1 σ v) (forget .. ≫ left ..)
    (by simp only [Category.assoc, F_tgt, right_tgt_assoc, left_src]; exact equation.symm)

variable (p k σ u v) in
/-- Rotate the chain, bringing final part to the beginning by Frobenius. -/
def rotate : marked p k σ (u ++ v) ⟶ marked p k σ (v.map (Step.map σ) ++ u) where
  app x := ⟨(rotateChain p k σ u v).app x, ⟨rfl,
    ((chain.near x.val.right).commens).trans (isMarked x).finite⟩⟩
  naturality φ x := Subtype.ext ((rotateChain ..).naturality φ x)


set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_left (x : marked p k σ (u ++ v) A) :
    ((rotate p k σ u v).app x).val.left = (F p k 1 σ v).app x.val.right := by
  simp [rotate, rotateChain]

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_right (x : marked p k σ (u ++ v) A) :
    ((rotate p k σ u v).app x).val.right = x.val.left := by
  simp [rotate, rotateChain]


set_option backward.isDefEq.respectTransparency.types false in
private lemma path_ext (x y : marked p k σ (u ++ v) A)
    (hl : x.val.left = y.val.left) (hr : x.val.right = y.val.right) : x = y := by
  have h := x.val.append_left_right
  simp only [hl, hr, Path.append_left_right] at h
  exact Subtype.ext h.symm

set_option backward.isDefEq.respectTransparency.types false in
instance : IsIso (rotate p k σ u v) := by
  rw [Space.isIso_iff_bijective]
  intro A
  have bij := (Space.isIso_iff_bijective (F p k 1 σ v)).mp inferInstance A
  constructor
  · intro x y h
    exact path_ext x y (by rw [← rotate_right, ← rotate_right, h])
      (bij.1 (by rw [← rotate_left, ← rotate_left, h]))
  · intro x
    obtain ⟨y,h⟩ := bij.2 x.val.left
    have eq := (isMarked x).equation
    have e : x.val.right.tgt = y.src := by
      apply ((Space.isIso_iff_bijective (latSpace.F p k n 1 σ)).mp inferInstance A).1
      rw [← F_app_src, h]
      exact eq.symm
    have z : IsMarked σ (x.val.right.append y e) :=
      ⟨congrArg (·.tgt) h.symm, ((chain.near y).symm.commens.trans (by
        rw [← e]; exact (isMarked x).finite))⟩
    exact ⟨⟨_, z⟩, path_ext _ _ (by simpa [rotate_left]) (by simp [rotate_right])⟩


set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_v (x : marked p k σ (u ++ v) A) (i : ℕ) :
    ((rotate p k σ u v).app x).val.v i =
      if i < v.length then (latSpace.F p k n 1 σ).app (x.val.v (u.length + i))
      else x.val.v (min (i-v.length) u.length) := by
  simp [rotate, rotateChain, Path.append_v]

lemma translate_v [Finite E] (x : marked p k σ w A) (j) (i : ℕ) :
    ((translate j w).app x).val.v i = (latSpace.translate j).app (x.val.v i) := rfl

lemma rotate_nil : rotate p k σ u [] = cast p k σ (List.append_nil u) := by
  refine Space.hom_ext fun _ x => Subtype.ext (Path.ext_of_le fun i h => ?_)
  rw [cast_v, rotate_v]
  simp [min_eq_left (show i ≤ u.length by simpa using h)]

set_option backward.isDefEq.respectTransparency.types false in
lemma translate_rotate [Finite E] (j) :
    translate j _ ≫ rotate p k σ u v = rotate p k σ u v ≫ translate j _ := by
  refine Space.hom_ext fun _ x => Subtype.ext (Path.ext fun i => ?_)
  simp only [comp_app, rotate_v, translate_v]
  split
  · exact congrArg (fun g => Hom.app g _) (latSpace.F_translate j)
  · rfl


lemma rotate_append :
    rotate p k σ (u++v) w ≫ cast p k σ (List.append_assoc ..).symm ≫
      rotate p k σ (_++u) v =
    cast p k σ (List.append_assoc ..) ≫ rotate p k σ u (v++w) ≫ cast p k σ (by simp) := by
  refine Space.hom_ext fun _ x => Subtype.ext (Path.ext fun i => ?_)
  simp only [comp_app, rotate_v, cast_v, List.length_append, List.length_map]
  split_ifs <;> try omega
  all_goals (congr 1; first | omega | congr 1; omega)

end marked

namespace MarkCH

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} [Finite E]
    [BM (Space k)]
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)
variable {r s t u v w : List (Step n E)}
variable {T : Space k}

variable (u v) in
/-- Rotation, without scalar normalization. -/
def rotate : MarkCH ρ (u++v) →ₗ[ℂ] MarkCH ρ (v.map (Step.map σ) ++ u) :=
  map ρ (marked.rotate p k σ u v) marked.translate_rotate

lemma rotate_of (h) (f : T ⟶ marked p k σ (u++v)) (x : CH T) (m : W) :
    rotate ρ u v (of ρ h f x m) = of ρ h (f ≫ marked.rotate p k σ u v) x m :=
  map_of ..

lemma transfer_of' (e : u = v) (h) (f : T ⟶ marked p k σ u) (x : CH T) (m : W) :
    transfer ρ e (of ρ h f x m) = of ρ h (f ≫ marked.cast p k σ e) x m :=
  transfer_of ..


lemma rotate_nil : rotate ρ u [] = transfer ρ (List.append_nil u) := by
  apply ext; intros
  rw [rotate_of, marked.rotate_nil]
  exact (transfer_of' ..).symm

lemma rotate_append :
    rotate ρ (w.map (Step.map σ) ++ u) v ∘ₗ transfer ρ (List.append_assoc ..).symm
      ∘ₗ rotate ρ (u++v) w =
    transfer ρ (by simp) ∘ₗ rotate ρ u (v++w) ∘ₗ transfer ρ (List.append_assoc ..) := by
  apply ext; intros
  simp only [LinearMap.comp_apply, rotate_of, transfer_of', Category.assoc]
  rw [marked.rotate_append]

lemma map_iso_grade (g : marked p k σ u ⟶ marked p k σ v) [IsIso g] (e) :
    Function.Bijective (map ρ g e) ∧
    ∀ i x, map ρ g e x ∈ grade ρ v i ↔ x ∈ grade ρ u i := by
  have e' : ∀ j, marked.translate j _ ≫ inv g = inv g ≫ marked.translate j _ :=
    fun j => by rw [← cancel_mono g, Category.assoc, Category.assoc, e]; simp
  have aux {u v} (a : marked p k σ u ⟶ marked p k σ v) (b) (ha hb)
      (h : a ≫ b = 𝟙 _) : Function.LeftInverse (map ρ b hb) (map ρ a ha) := by
    have t := map_comp ρ h ha hb (fun _ => by simp)
    rw [map_id] at t
    intro x
    exact LinearMap.congr_fun t x
  have h := aux g (inv g) e e' (by simp)
  refine ⟨⟨h.injective, (aux _ _ e' e (by simp)).surjective⟩,
    fun i x => ⟨fun y => ?_, fun z => map_grade ρ g e i z⟩⟩
  rw [← h x]; exact map_grade _ _ _ _ y

lemma rotate_bijective : Function.Bijective (rotate ρ u v) :=
  (map_iso_grade ..).1

lemma rotate_mem (i : ℤ) (x : MarkCH ρ (u++v)) :
    rotate ρ u v x ∈ grade ρ _ i ↔ x ∈ grade ρ _ i :=
  (map_iso_grade ..).2 _ _

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications

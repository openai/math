import OAI.Topology.HomotopyGroup.HomotopyExtension

/-!
In a simply connected acyclic space, every based simplex is nullhomotopic relative to its boundary.
The resulting simplex contractions agree on faces.
-/

/-! ## Filling a simplex horn -/

namespace OAI.Topology.HomotopyGroup

open SingularHomology SingularHomology.Chains Function Set Filter _root_.Topology TopologicalSpace
  Metric
open SingularHomology.SimplexCone
open scoped unitInterval
noncomputable section
variable {X : Type*} [TopologicalSpace X]
namespace SimplexBoundary
variable {n : ℕ} (i : Fin (n+2))

def horn := faceUnion {i}ᶜ

private def minOtherCoord (x : Simplex (n+1)) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n+1) => x (i.succAbove j))

private lemma minOtherCoord_le (x : Simplex (n+1)) (j) : minOtherCoord i x ≤ x (i.succAbove j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

private lemma minOtherCoord_nonneg (x : Simplex (n+1)) : 0 ≤ minOtherCoord i x :=
  Finset.le_inf' _ _ fun _j _ => Analysis.FunctionSimplex.stdSimplex.zero_le x _

private lemma continuous_minOtherCoord : Continuous (minOtherCoord i) :=
  Continuous.finset_inf'_apply _ (fun j _ => (continuous_apply (i.succAbove j)).comp
      continuous_subtype_val)

private lemma minOtherCoord_eq_zero (x : Simplex (n+1)) (w : x ∈ horn i) :
    minOtherCoord i x = 0 := by
 obtain ⟨j,t,h⟩:=w; have u : j≠i:=t; rcases Fin.eq_self_or_eq_succAbove i j with k|⟨j,rfl⟩; exact (u k).elim; exact le_antisymm ((minOtherCoord_le i x j).trans_eq h) (minOtherCoord_nonneg ..)

private def retractCoord (x : Simplex (n+1)) (j : Fin (n+2)) :=
  if j = i then x j + (n+1 : ℝ)*minOtherCoord i x else x j-minOtherCoord i x

private def retractPoint (x : Simplex (n+1)) : Simplex (n+1) := by
 refine ⟨retractCoord i x,fun j=>?_,?_⟩; rcases Fin.eq_self_or_eq_succAbove i j with l|⟨j,rfl⟩; rw [l, retractCoord,ite_eq_left rfl]; exact add_nonneg (Analysis.FunctionSimplex.stdSimplex.zero_le ..) (mul_nonneg (by positivity) (minOtherCoord_nonneg ..)); rw [retractCoord,ite_eq_right (Fin.succAbove_ne i j),sub_nonneg]; exact minOtherCoord_le ..
 rw [Fin.sum_univ_succAbove _ i]; have u := Analysis.FunctionSimplex.stdSimplex.sum_eq_one x; rw [Fin.sum_univ_succAbove _ i] at u; simp only [retractCoord, ite_true, Fin.succAbove_ne, ite_false]
 simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; linarith

lemma exists_horn_retraction : ∃ f : C(Simplex (n+1), ↥(horn i)), ∀ x : horn i, f x.val = x := by
 have H (x : Simplex (n+1)): retractPoint i x ∈ horn i:= by obtain ⟨j,-,w⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j=> x (i.succAbove j); exact ⟨i.succAbove j, Fin.succAbove_ne i j, by change retractCoord i _ _=0; rw [retractCoord,ite_eq_right (Fin.succAbove_ne i j),show minOtherCoord i x=_ from w,sub_self]⟩
 have k : Continuous (retractPoint i) := by
   apply Continuous.subtype_mk; apply continuous_pi; intro j; change Continuous (fun x : Simplex (n+1) => retractCoord i x j); unfold retractCoord; split_ifs; exact ((continuous_apply j).comp continuous_subtype_val).add (continuous_const.mul (continuous_minOtherCoord i)); exact ((continuous_apply j).comp continuous_subtype_val).sub (continuous_minOtherCoord i)
 refine ⟨⟨fun x => ⟨retractPoint i x, H x⟩, k.subtype_mk H⟩, ?_⟩; intro x; apply Subtype.ext; change retractPoint i x.val = x.val; apply DFunLike.ext; intro j; change retractCoord ..= _; unfold retractCoord; rw [minOtherCoord_eq_zero i x.val x.prop, mul_zero, add_zero, sub_zero, ite_self]

lemma exists_horn_filler (f : Fin (n+2) → C(Simplex n, X)) (h : ∀ j w, j ≠ i→ w ≠ i→ ∀ x y :
      Simplex n, facet j x = facet w y→ f j x = f w y) :
    ∃ g : C(Simplex (n+1), X), ∀ j ≠ i, g.comp (facet j) = f j := by
 obtain ⟨p, v⟩ := FaceGluing.glue_faces ({i}ᶜ) f (fun j v w t => h j w v t); obtain ⟨K, k⟩ := exists_horn_retraction i; refine ⟨p.comp K, fun x t => ContinuousMap.ext ?_⟩; intro y; let e : facet x y ∈ faceUnion {i}ᶜ := facet_mem_faceUnion x t y; change p (K (facet x y)) = _; rw [show K (facet x y) = (⟨facet x y, e⟩ : faceUnion {i}ᶜ) from k ⟨_, e⟩]; exact v x t y

private lemma facet_mem_horn (x : Simplex n) (h : x ∈ SimplexBoundary.boundary n) :
    facet i x ∈ horn i := by
  obtain ⟨j, h⟩ := h; exact ⟨i.succAbove j, Fin.succAbove_ne i j, (SimplexCone.facet_apply_succAbove i x j).trans h⟩

lemma missing_faces_homotopic (f g : C(Simplex (n+1), X)) (p : ∀ j ≠ i, f.comp (facet j) =
      g.comp (facet j)) :
    (f.comp (facet i)).HomotopicRel (g.comp (facet i)) (SimplexBoundary.boundary n) := by
 have w {x} (e : x∈ horn i) : f x=g x:= by obtain ⟨j,v,h⟩:=e; obtain ⟨x,rfl⟩:= (mem_range_facet x j).2 h; exact DFunLike.congr_fun (p j v) x
 obtain ⟨K,r⟩:= exists_horn_retraction i; let S := (Chains.inclusion (horn i)).comp K; have eq (x y : Simplex (n+1)) : True:= trivial; let L (x : I × Simplex n) := (facet i x.2); let H (x : I × Simplex n) : Simplex (n+1) := ⟨(1-x.1.val) • (L x).val + x.1.val • (S (L x)).val, Analysis.FunctionSimplex.convex_stdSimplex ℝ _ (L x).prop (S (L x)).prop (unitInterval.one_minus_nonneg _) x.1.prop.1 (by simp)⟩; have c : Continuous H:= by apply Continuous.subtype_mk; have l : Continuous L:= (facet i).continuous.comp continuous_snd; fun_prop
 have ot (x : Simplex n) : H (0,x)= facet i x:= by apply Subtype.ext; simp [H,L]
 have rt (x : Simplex n) : H (1,x)= S (facet i x):= by apply Subtype.ext; simp [H,L]
 have a (r' : I) (x : Simplex n) (t : x∈SimplexBoundary.boundary n) : H (r',x)= facet i x:= by apply Subtype.ext; change (1-r'.val) • (facet i x).val+r'.val • ((S (facet i x)).val)= _; rw [show S (facet i x)=facet i x from (congrArg Subtype.val (r (⟨_,facet_mem_horn i x t⟩:horn i))), ← add_smul,sub_add_cancel,one_smul]
 have U (f : C(Simplex (n+1), X)) :
     Nonempty ((f.comp (facet i)).HomotopyRel (f.comp (S.comp (facet i)))
         (SimplexBoundary.boundary n)) := by
    refine ⟨{ toContinuousMap := f.comp ⟨H, c⟩
              map_zero_left x := congrArg f (ot x)
              map_one_left x := congrArg f (rt x)
              prop' t := fun x b => congrArg f (a t x b)}⟩
 have v : f.comp (S.comp (facet i)) = g.comp (S.comp (facet i)) := ContinuousMap.ext (fun x => w (K (facet i x)).prop); exact ContinuousMap.HomotopicRel.trans (U f) (v ▸ ContinuousMap.HomotopicRel.symm (U g))

end SimplexBoundary
end

end OAI.Topology.HomotopyGroup

/-! ## Based homotopy classes -/

namespace OAI.Topology.HomotopyGroup

open Function Set Filter _root_.Topology TopologicalSpace SingularHomology SingularHomology.Chains
  SimplexBoundary
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X]
variable (x : X) {n : ℕ}

@[ext] structure BasedSimplex (n : ℕ) where
 simplex : SingularSimplex X n
 boundary_eq (y) : y ∈ SimplexBoundary.boundary n→ simplex y = x

namespace BasedSimplex

def const (n) : BasedSimplex x n := ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩

instance (n) : Nonempty (BasedSimplex x n) := ⟨const ..⟩

instance homotopySetoid (n) : Setoid (BasedSimplex x n) :=
  ⟨fun a b => a.simplex.HomotopicRel b.simplex (SimplexBoundary.boundary n), {
 refl := fun _ => ContinuousMap.HomotopicRel.refl ..
 symm := fun x => ContinuousMap.HomotopicRel.symm x
 trans := fun t u => ContinuousMap.HomotopicRel.trans t u }⟩

abbrev HomotopyClasses (x : X) (n : ℕ) := Quotient (homotopySetoid x n)

variable {x}

def homotopyClass (u : BasedSimplex x n) : HomotopyClasses x n := Quotient.mk' u

lemma homotopyClass_eq_iff {u v : BasedSimplex x n} :
    homotopyClass u = homotopyClass v ↔ u.simplex.HomotopicRel v.simplex
      (SimplexBoundary.boundary n) := Quotient.eq

local notation "N" => Fin (n+2)
def HasFilling (v : N → BasedSimplex x n) :=
  ∃ a : SingularSimplex X (n+1), ∀ i, a.comp (facet i) = (v i).simplex

lemma hasFilling_of_homotopic {v w : N → BasedSimplex x n} (p : HasFilling v)
    (h : ∀ i, (v i).homotopyClass = (w i).homotopyClass) :
    HasFilling w := by
 let Q(i : N) := (homotopyClass_eq_iff.1 (h i)).some; obtain ⟨g, a⟩ := p; let H (i : N) := (Q i).toHomotopy.toContinuousMap; obtain ⟨u, f⟩ := FaceGluing.glue_family (Y:=↥I) univ H (by
   intro i _ j _ t a b u; by_cases v' : i = j; subst j; rw [(SimplexBoundary.isClosedEmbedding_facet i).injective u]
   exact (((Q i).eq_fst t (mem_boundary_of_overlap v' u)).trans ((v i).boundary_eq _ (mem_boundary_of_overlap v' u))).trans (((Q j).eq_fst t (mem_boundary_of_overlap (Ne.symm v') u.symm)).trans ((v j).boundary_eq _ (mem_boundary_of_overlap (Ne.symm v') u.symm))).symm)
 let L : RadialPair (faceUnion (univ : Set (Fin (n+2)))) := faceUnion_univ.symm ▸ RadialPair.Simplex.boundaryPair (n+1); obtain ⟨D, G, F⟩ := L.extend_homotopy g u (by
   rintro ⟨x, i, t, h⟩; obtain ⟨y, rfl⟩ := (SimplexBoundary.mem_range_facet x i).2 h; exact (DFunLike.congr_fun (a i) y).trans (((f 0 i (mem_univ _) y).trans ((Q i).map_zero_left y)).symm))
 refine ⟨D.comp (ContinuousMap.prodMk (.const _ 1) (.id _)), fun i => ContinuousMap.ext ?_⟩; intro s; exact ((F (1, ⟨facet i s, facet_mem_faceUnion i (mem_univ _) s⟩)).trans (f 1 i (mem_univ _) s)).trans ((Q i).map_one_left s)

variable (x)

def ClassesFill (f : N→ HomotopyClasses x n) : Prop :=
  ∃ v : N→ BasedSimplex x n, (∀ i, (v i).homotopyClass = f i) ∧ HasFilling v

variable {x}

lemma classesFill_iff (v : N→ BasedSimplex x n) {f} (k : ∀ i, (v i).homotopyClass = f i) :
    ClassesFill x f ↔ HasFilling v :=
  ⟨fun ⟨_w, T, D⟩ => hasFilling_of_homotopic D (fun i => (T i).trans (k i).symm),
      fun h => ⟨v, k, h⟩⟩

lemma exists_representatives (k : N → HomotopyClasses x n) :
    ∃ (v : N→ BasedSimplex x n), ∀ i, (v i).homotopyClass = k i := by
  choose g h using fun i => Quotient.exists_rep (k i); exact ⟨g, h⟩

lemma exists_unique_filler (x : X) (k : N → HomotopyClasses x n) (i : N) :
    ∃! y : HomotopyClasses x n, ClassesFill x (update k i y) := by
 obtain ⟨v, p⟩ := exists_representatives k; let u(j : N) := (v j).simplex; obtain ⟨H, F⟩ := SimplexBoundary.exists_horn_filler i u (by
   intro j q h t a b e; by_cases w : j = q; subst q; rw [(SimplexBoundary.isClosedEmbedding_facet j).injective e]; exact ((v j).boundary_eq a (mem_boundary_of_overlap w e)).trans ((v q).boundary_eq b (mem_boundary_of_overlap (Ne.symm w) e.symm)).symm)
 have l : ∀ y ∈ SimplexBoundary.boundary n, (H.comp (facet i)) y = x := by
   rintro y ⟨j, t⟩; let s := i.succAbove j; obtain ⟨y', v₁⟩ := (SimplexBoundary.mem_range_facet (facet i y) s).2 ((SimplexCone.facet_apply_succAbove i y j).trans t);
   exact (congrArg H v₁.symm).trans ((DFunLike.congr_fun (F s (Fin.succAbove_ne _ _)) y').trans
       ((v s).boundary_eq y' (mem_boundary_of_overlap (Fin.succAbove_ne _ _) v₁)))
 let g : BasedSimplex x n := ⟨_, l⟩
 have a (x' : BasedSimplex x n) := classesFill_iff (update v i x') (f := update k i x'.homotopyClass) (fun j => by by_cases t : j = i; subst j; simp; rw [update_of_ne t, update_of_ne t, p])
 have h : HasFilling (update v i g) := ⟨H, fun j => by by_cases t : j = i; subst j; rw [update_self]; rw [update_of_ne t]; exact F j t⟩
 refine ⟨homotopyClass g, (a g).2 h, ?_⟩; intro y t; obtain ⟨z, rfl⟩ := Quotient.exists_rep y; obtain ⟨D, v'⟩ := (a z).mp t; refine homotopyClass_eq_iff.2 ?_; have w := SimplexBoundary.missing_faces_homotopic i D H (fun j t => by rw [v', update_of_ne t, F j t]); erw [v' i, update_self] at w; exact w

namespace Degeneracy
variable (i : Fin (n+1))

private def collapse : C(Simplex (n+1), Simplex n) :=
  ⟨_, Analysis.FunctionSimplex.stdSimplex.continuous_map i.predAbove⟩

private lemma predAbove_succAbove (j : Fin (n+1)) : i.predAbove (i.succ.succAbove j) = j := by
 apply Fin.succAbove_right_injective (p := i.succ); rw [Fin.succ_succAbove_predAbove (Fin.succAbove_ne _ _)]

lemma collapse_facet_left : (collapse i).comp (facet i.castSucc)=.id _ := by
  apply ContinuousMap.ext; intro x; change Analysis.FunctionSimplex.stdSimplex.map _ (Analysis.FunctionSimplex.stdSimplex.map _ x) = x; rw [Analysis.FunctionSimplex.stdSimplex.map_comp_apply, show i.predAbove ∘ i.castSucc.succAbove = id from funext (Fin.predAbove_succAbove i), Analysis.FunctionSimplex.stdSimplex.map_id_apply]

lemma collapse_facet_right : (collapse i).comp (facet i.succ)=.id _ := by
  apply ContinuousMap.ext; intro x; change Analysis.FunctionSimplex.stdSimplex.map _ (Analysis.FunctionSimplex.stdSimplex.map _ x) = x; rw [Analysis.FunctionSimplex.stdSimplex.map_comp_apply, show i.predAbove ∘ i.succ.succAbove = id from funext (predAbove_succAbove i), Analysis.FunctionSimplex.stdSimplex.map_id_apply]

lemma collapse_mem_boundary (j : N) (t : j ≠ i.castSucc) (h : j ≠ i.succ) (x) :
    collapse i (facet j x) ∈ SimplexBoundary.boundary n := by

 have k (a : Fin (n+1)) : i.predAbove (j.succAbove a) ≠ i.predAbove j := by
   intro p; apply Fin.succAbove_ne j a; by_cases w : j.succAbove a = i.castSucc; swap; rw [← Fin.succAbove_predAbove (p := i) w, p, Fin.succAbove_predAbove t];
   calc
    _ = i.succ.succAbove (i.predAbove (j.succAbove a)) := (Fin.succ_succAbove_predAbove (p := i) (w ▸ (show i.castSucc ≠ i.succ from ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl)))).symm
    _ = _ := p ▸ Fin.succ_succAbove_predAbove h
 refine ⟨i.predAbove j, ?_⟩; change Analysis.FunctionSimplex.stdSimplex.map _ (Analysis.FunctionSimplex.stdSimplex.map _ _) _ = 0; rw [Analysis.FunctionSimplex.stdSimplex.map_comp_apply]; simp [FunOnFinite.linearMap_apply_apply, k]

lemma hasFilling_adjacent (f : BasedSimplex x n) :
    HasFilling (fun j : N => if j = i.castSucc ∨ j = i.succ then f else const x n) := by
 refine ⟨f.simplex.comp (collapse i),fun j=>?_⟩; dsimp only; by_cases t : j=i.castSucc ∨ j=i.succ; rw [ite_eq_left t,ContinuousMap.comp_assoc]; rcases t with t|t; subst j; rw [collapse_facet_left i]; exact ContinuousMap.comp_id ..; subst j; rw [collapse_facet_right i]; exact ContinuousMap.comp_id ..
 rw [ite_eq_right t]; exact ContinuousMap.ext (fun x => f.boundary_eq _ (collapse_mem_boundary i j (fun v => t (.inl v)) (fun v => t (.inr v)) x))

end Degeneracy
end BasedSimplex
end

end OAI.Topology.HomotopyGroup

/-! ## The filling relation on based homotopy classes -/

namespace OAI.Topology.HomotopyGroup.BasedSimplex

open Function Set Filter _root_.Topology TopologicalSpace SingularHomology SingularHomology.Chains
  SimplexBoundary
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {x : X} (n : ℕ)
local notation "Y" => HomotopyClasses x n
local notation "W" => Fin (n+2)
local notation "K" => Fin (n+3)
namespace HornFilling
variable {n}

private lemma puncturedRow_apply (f : ℕ→ℕ→ Y) (i : K) (j : W) :
    puncturedRow f i.val j.val = f i.val (i.succAbove j).val := by
 cases lt_or_ge j.val i.val with
 | inl h => rw [puncturedRow,ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
 | inr h=> rw [puncturedRow,ite_eq_right h.not_gt,Fin.succAbove_of_le_castSucc _ _ h]; rfl

private lemma succAbove_left (F : K→ K→ BasedSimplex x n) (i j : W) (h : i ≤ j ) :
    F i.castSucc (i.castSucc.succAbove j) = F i.castSucc j.succ := by
  rw [Fin.succAbove_of_le_castSucc _ _ h]

private lemma succAbove_right (F : K→ K→ BasedSimplex x n) (i j : W) (h : i ≤ j ) :
    F j.succ (j.succ.succAbove i) = F j.succ i.castSucc := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)]

private lemma hasFilling_missing_row (f : K→ K→ BasedSimplex x n) (F : ∀ i j, f i j = f j i) (i : K)
    (t : C(Simplex (n+2), X)) (k : ∀ a ≠ i, HasFilling fun j => f a (a.succAbove j))
 (g : ∀ a ≠ i, ∀ j : W, (t.comp (facet a)).comp (facet j) = (f a (a.succAbove j)).simplex) :
   HasFilling (fun j : W => f i (i.succAbove j)) := by
 refine ⟨t.comp (facet i),fun j=>?_⟩; rcases lt_or_ge j.val i.val with l|l
 · obtain ⟨i,rfl⟩:= Fin.eq_succ_of_ne_zero (i:=i) (by intro f; rw [f] at l; simp at l); have a: j ≤ i := by rw [Fin.val_succ] at l; omega
   rw [ContinuousMap.comp_assoc, ← facet_facet a, ← ContinuousMap.comp_assoc, g j.castSucc (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr a)) i]; exact congrArg BasedSimplex.simplex ((succAbove_left f j i a).trans ((F _ _).trans (succAbove_right f _ _ a).symm))
 obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by intro f; rw [f] at l; simp at l; omega); have a : i ≤ j := l; rw [ContinuousMap.comp_assoc, facet_facet a, ← ContinuousMap.comp_assoc, g j.succ (ne_of_gt (Fin.castSucc_lt_succ_iff.mpr a)) i]; exact congrArg BasedSimplex.simplex ((succAbove_right f i j a).trans ((F _ _).trans (succAbove_left f i j a).symm))

lemma classesFill_missing_row (f : ℕ→ℕ→ Y) (H : ∀ i j, i ≤ n+2→ j ≤ n+2→ f i j = f j i) (i : ℕ)
    (h : i ≤ n+2) (k : ∀ j ≤ n+2, i ≠ j→ ClassesFill x (n := n) (puncturedRow f j ∘ Fin.val)) :
    ClassesFill x (n := n) (puncturedRow f i ∘ Fin.val) := by
 choose c w using (Quotient.exists_rep (s := BasedSimplex.homotopySetoid x n))
 let F (a b : K) := c (f a.val b.val); let L := (⟨i, by omega⟩ : K); let g(i : K) (j : W) : BasedSimplex x n := F i (i.succAbove j); have u(i : K) : ClassesFill x (puncturedRow f i.val ∘ Fin.val) ↔ HasFilling (g i) := classesFill_iff (g i) fun j => (show _ = f i.val (i.succAbove j).val from w _).trans (puncturedRow_apply f i j).symm
 have M (i j : K) : F i j = F j i := congrArg c (H _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)); have p (j : K) (t : j ≠ L) : HasFilling (g j) := (u j).1 (k j (Nat.le_of_lt_succ j.isLt) (fun e => t (Fin.ext e.symm)))

 classical
 let : Nonempty (SingularSimplex X (n+1)) := ⟨ContinuousMap.const _ x⟩
 choose! a b using (fun (j : K) (v : j ≠ L) => (p j v : ∃ t : SingularSimplex X (n+1), ∀ i, t.comp (facet i) = (g j i).simplex)); obtain ⟨v, q⟩ := SimplexBoundary.exists_horn_filler (n := n+1) L a (by
   intro i j h u' y t e; apply agree_of_face_identities (V := {L}ᶜ) (f := a) _ i j y h u' _ e; intro i j h f g; rw [b i.castSucc f j, b j.succ g i]; exact congrArg BasedSimplex.simplex ((succAbove_left F i j h).trans ((M _ _).trans (succAbove_right F i j h).symm)))
 apply (u L).2; apply hasFilling_missing_row F M L v p; intro a t i; rw [q a t]; exact b a t i

end HornFilling
variable (x)

def fillingRelation : FillingRelation Y (n+2) where
 basepoint := homotopyClass (const x n)
 Fills f := ClassesFill x (f ∘ Fin.val)
 fills_congr r:= by rename_i f g; rw [show (f ∘ Fin.val : W→Y)=g ∘ Fin.val from funext fun i=> r _ i.isLt]
 fills_adjacent i k f := by
   obtain ⟨f, rfl⟩ := Quotient.exists_rep f; let a : Fin (n+1) := ⟨i, by omega⟩; let F (x' : W) := if x' = a.castSucc ∨ x' = a.succ then f else const x n
   apply (classesFill_iff F _).2 (Degeneracy.hasFilling_adjacent a f); intro j; unfold F; have u : j=a.castSucc ∨ j=a.succ ↔ InBlock i 2 j.val:= by simp only [InBlock,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,a]; omega
   simp only [u, Function.comp_apply]; unfold replaceBlock; split_ifs <;> rfl
 fills_const := ⟨fun i => const .., fun i => rfl, ⟨ContinuousMap.const _ x, fun i => rfl⟩⟩
 uniqueFiller f i l := by
   have e (t) : (update f i t ∘ (Fin.val (n := n+2))) = Function.update (f ∘ Fin.val) ⟨i, l⟩ t := funext (fun j => by by_cases v : j.val = i; rw [show j = ⟨i, l⟩ from Fin.ext v]; simp; simp [Function.update_of_ne (show j ≠ ⟨i, l⟩ from fun t => v (congrArg Fin.val t)), Function.update_of_ne v]); simpa only [e] using exists_unique_filler x (k := f ∘ Fin.val) (i := ⟨i, l⟩)
 fills_missing_row f u := HornFilling.classesFill_missing_row f u

lemma alternating_sum_eq_zero (h : 2 ≤ n) (f : W → BasedSimplex x n) (g : HasFilling f) :
    letI := (fillingRelation x n).addCommGroup (by omega)
    ∑ i, (-1 : ℤ)^i.val • (f i).homotopyClass = 0 := by
  let := (fillingRelation x n).addCommGroup (by omega)
  let a (i : ℕ) := if p : i < n + 2 then (f ⟨i, p⟩).homotopyClass else 0
  have k : (fillingRelation x n).Fills a :=
    (classesFill_iff f (f := a ∘ Fin.val) (fun i => by change _ = a i.val; simp [a, i.isLt])).2 g
  have p := (fillingRelation x n).alternating_sum_eq_zero (by omega) a k
  rw [← Fin.sum_univ_eq_sum_range] at p
  simpa [a] using p

end

end OAI.Topology.HomotopyGroup.BasedSimplex

namespace OAI.Topology.HomotopyGroup

open Function Set Filter _root_.Topology TopologicalSpace SingularHomology SingularHomology.Chains
  SimplexBoundary
open scoped unitInterval
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X}
namespace RadialPair
variable (p : RadialPair A)

include p
lemma extend_endpoint_homotopy (f : C(I × X, Y)) (g : C(X, Y)) (u : C(I × X, Y))
    (v : ∀ x : X, u (0, x) = f (1, x)) (w : ∀ x : X, u (1, x) = g x) (q : ∀ t : I, ∀ x ∈ A,
        u (t, x) = f (1, x)) : ∃ H : C(I × X, Y),
     (∀ t ∈ ({0} : Set (↥I)), ∀ x : X, H (t, x) = f (t, x)) ∧ (∀ t : I, ∀ x ∈ A, H (t, x) =
         f (t, x)) ∧ ∀ x : X, H (1, x) = g x := by
 let W := endpoints ×ˢ (univ:Set X) ∪ univ×ˢ A; let z:= intervalPair.productPair p; let L : Set (I × W):= {x | x.2.val.1 = 1}; let V : Set (I × W):= {x | x.2.val.1=0∨ x.2.val.2∈ A};
 let h (x : V) := f x.val.2.val; let a (x : L) := u (x.val.1, x.val.2.val.2); have e {x : I × W} (b : x ∈ L) (k : x ∈ V) : h ⟨x, k⟩ = a ⟨x, b⟩ := by
   rcases k with o|o; exact zero_ne_one (o.symm.trans b) |>.elim
   unfold h a; dsimp; rw [q x.1 _ o]; exact congrArg f (Prod.ext b rfl)
 have i : IsClosed V := (isClosed_eq (by fun_prop) continuous_const).union (p.isClosed.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))); have l : IsClosed L := isClosed_eq (by fun_prop) continuous_const
 have j : V∪L = univ := by
   apply eq_univ_of_forall; intro x; rcases (show x.2.val∈ endpoints×ˢ (univ:Set X)∪ univ ×ˢ A from x.2.prop) with b|b; rcases b.1 with z|h; exact Or.inl (.inl z); exact Or.inr h; exact Or.inl (.inr b.2)
 obtain ⟨G, p0, t⟩ := glue_closed i l j ⟨h, by unfold h; fun_prop⟩ ⟨a, by unfold a; fun_prop⟩ (fun _ c d => e d c); let K (x : W) : f x.val = G (0, x) := by
     rcases (show (0,x)∈ V∪L from j ▸ mem_univ _) with b|b; exact (p0 ⟨(0,x),b⟩).symm; have k : (1,x.val.2)=x.val := Prod.ext (Eq.symm (show x.val.1=1 from b)) rfl; exact ((t ⟨(0,x),b⟩).trans ((v _).trans (congrArg f k))).symm
 obtain ⟨J, c, Z⟩ := z.extend_homotopy f G K; refine ⟨J.comp (ContinuousMap.prodMk (.const _ 1) (.id _)), ?_, ?_, ?_⟩; intro t b x; let X' : W := ⟨(t, x), Or.inl ⟨Or.inl (show t = 0 from b), mem_univ _⟩⟩; exact (Z (1, X')).trans (p0 ⟨(1, X'), Or.inl (show t = 0 from b)⟩); intro t x k; let K : W := ⟨(t, x), Or.inr ⟨mem_univ _, k⟩⟩; exact (Z (1, K)).trans (p0 ⟨(1, K), Or.inr k⟩); intro x; let L : W := ⟨(1, x), Or.inl ⟨Or.inr (show (1:↥I) ∈ ({1} : Set (↥I)) from rfl), mem_univ _⟩⟩; exact (Z (1, L)).trans ((t ⟨(1, L), rfl⟩).trans (w _))

end RadialPair
namespace Hurewicz
variable {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)

def Vanishes :=
  ∀ (f : BasedSimplex x n), f.simplex.HomotopicRel (BasedSimplex.const x n).simplex
    (SimplexBoundary.boundary n)

variable {x n} {p : ℕ → Prop}

structure SimplexHomotopies (x : X) (p : ℕ→Prop) (m : ℕ) where
    homotopy : ∀ n : ℕ, SingularSimplex X n → C(I × Simplex n, X)
    at_zero (n : ℕ) (v : n ≤ m) (f : SingularSimplex X n) (t) : homotopy n f (0, t) = f t
    at_one (n : ℕ) (v : n ≤ m) (u : p n) (f : SingularSimplex X n) (t) : homotopy n f (1, t) = x
    fixes_const (n : ℕ) (v : n ≤ m) (t) : homotopy n (ContinuousMap.const _ x) t = x
    on_facet (n : ℕ) (v : n+1 ≤ m) (f : SingularSimplex X (n+1)) (t : I) (s : Simplex n) (i) : homotopy (n+1) f (t, facet i s) = homotopy n (f.comp (facet i)) (t, s)

variable (r : BasedSimplex x n)

private def endpoint (F : C(I× Simplex n, X)) : C(Simplex n, X) :=
  F.comp (ContinuousMap.prodMk (.const _ 1) (.id _))

theorem extend_boundary_homotopy (d : SingularSimplex X n)
    (L : C(I×(SimplexBoundary.boundary n), X)) (w : ∀ x : SimplexBoundary.boundary n, d x.val =
      L (0, x)) (k : p n → ∀ x' : SimplexBoundary.boundary n, L (1, x') = x)
    (h : p n→ Vanishes x n) :
    ∃ V : C(I×Simplex n, X), (∀ x, V (0, x) = d x) ∧ (∀ a : I, ∀ t : SimplexBoundary.boundary n,
        V (a, t.val) = L (a, t)) ∧ (p n→ ∀ t : Simplex n, V (1, t) = x) := by
 let z := RadialPair.Simplex.boundaryPair n; obtain ⟨g, F, H⟩ := z.extend_homotopy d L w; by_cases v : p n; swap; exact ⟨g, F, fun a t => H (a, t), fun t => (v t).elim⟩
 let r : BasedSimplex x n := ⟨endpoint g, fun y b => (H (1, ⟨y, b⟩)).trans (k v _)⟩; obtain ⟨Y⟩ := h v r; obtain ⟨G, l, q, a⟩ := z.extend_endpoint_homotopy g (ContinuousMap.const _ x) Y.toHomotopy.toContinuousMap (fun x => Y.map_zero_left x) (fun x => Y.map_one_left x) (fun t x v => Y.eq_fst _ v);
 exact ⟨G, fun y => (l 0 rfl y).trans (F y), fun x t => (q x t t.prop).trans (H (x, t)), fun _ => a⟩

end Hurewicz
end

end OAI.Topology.HomotopyGroup

/-! ## Homotopies compatible on faces -/

namespace OAI.Topology.HomotopyGroup.Hurewicz

open Function Set Filter _root_.Topology TopologicalSpace Metric SingularHomology
  SingularHomology.Chains SimplexBoundary
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ} {p : ℕ→ Prop}

lemma boundary_zero : SimplexBoundary.boundary 0=∅:= by
 apply eq_empty_of_forall_notMem; rintro x ⟨i, u⟩; have k := Analysis.FunctionSimplex.stdSimplex.sum_eq_one x; fin_cases i; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at k; exact zero_ne_one (u.symm.trans k)

namespace SimplexHomotopies

lemma exists_zero (h : p 0→ Vanishes x 0) : Nonempty (SimplexHomotopies x p 0) := by
 classical
 have v (f : SingularSimplex X 0) :
     ∃ H : C(I × Simplex 0, X), (∀ x', H (0, x') = f x') ∧ (p 0→ ∀ t, H (1, t) = x) ∧
       (f = ContinuousMap.const _ x→ ∀ t, H t = x) := by
   by_cases t : f = ContinuousMap.const _ x; subst f; exact ⟨.const _ x, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩; let L : IsEmpty (SimplexBoundary.boundary 0) := boundary_zero ▸ inferInstanceAs (IsEmpty ↥(∅:Set (Simplex 0))); obtain ⟨a, v, -, w⟩ := extend_boundary_homotopy f (ContinuousMap.const _ x) (fun y => isEmptyElim y) (fun _ t => rfl) h; exact ⟨a, v, w, fun u => (t u).elim⟩
 choose G a b c using v; let f : ∀ n, SingularSimplex X n→ C(I × Simplex n, X) := Function.update (fun n (p : SingularSimplex X n) => ContinuousMap.const (↥I × Simplex n) x) 0 G; have t : f 0 = G := update_self ..; exact ⟨⟨f, by intro n p X t'; obtain rfl := Nat.eq_zero_of_le_zero p; rw [t]; exact a X t', by intro n p u y q; obtain rfl := Nat.eq_zero_of_le_zero p; rw [t]; exact b y u q, by intro n l v; obtain rfl := Nat.eq_zero_of_le_zero l; rw [t]; exact c _ rfl v, by intro n v; omega⟩⟩

variable (g : SimplexHomotopies x p n)

private def facetHomotopy (f : SingularSimplex X (n+1)) (i : Fin (n+2)) :=
  g.homotopy n (f.comp (facet i))

private lemma facetHomotopy_agree (f : SingularSimplex X (n+1)) {i j : Fin (n+2)} {t t' : Simplex n}
    (h : facet i t = facet j t') (y : I) :
    facetHomotopy g f i (y, t) = facetHomotopy g f j (y, t') := by
 cases n with
 | zero=> by_cases t:i=j; subst j; rw [(SimplexBoundary.isClosedEmbedding_facet i).injective h]; exact (boundary_zero ▸ (SimplexBoundary.mem_boundary_of_overlap t h)).elim
 | succ n=>
   let H (i : Fin (n+3)) : C(Simplex (n+1), X) := (facetHomotopy g f i).comp (ContinuousMap.prodMk (.const _ y) (.id _)); refine agree_of_face_identities (f := H) (V := univ) ?_ i j _ (mem_univ _) (mem_univ _) _ h; intro i j l _ _; refine ContinuousMap.ext (fun z => ?_)
   change g.homotopy (n+1) (f.comp (facet i.castSucc)) (y, facet j z) = g.homotopy (n+1) (f.comp (facet j.succ)) (y, facet i z); rw [g.on_facet n le_rfl, g.on_facet n le_rfl, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, facet_facet l]

private def boundaryHomotopy (f : SingularSimplex X (n+1)) :
    C(I × SimplexBoundary.boundary (n+1), X) :=
  (FaceGluing.glue_family univ (facetHomotopy g f) (fun _ _ _ _ y _ _ v => facetHomotopy_agree g f v
        y)).choose.comp (ContinuousMap.prodMk (.fst) ⟨fun p => ⟨p.2.val,
          (Set.ext_iff.mp (SimplexBoundary.faceUnion_univ (n := n+1)) _).2 p.2.prop⟩, by fun_prop⟩)
include g
private lemma boundaryHomotopy_apply (f : SingularSimplex X (n+1)) (t : Simplex n) (s : I) (i) :
    boundaryHomotopy g f (s, ⟨facet i t, facet_mem_boundary i t⟩) = facetHomotopy g f i (s, t) :=
  (FaceGluing.glue_family univ (facetHomotopy g f) (fun _a _ _b _ y _ _ v => facetHomotopy_agree g f
        v y)).choose_spec s i (mem_univ i) t

private lemma exists_extension (f : SingularSimplex X (n+1)) (h : p (n+1)→ Vanishes x (n+1))
    (w : p (n+1)→p n) :
    ∃ H : C(I × Simplex (n+1), X), (∀ x', H (0, x') = f x') ∧
     (∀ i t s, H (t, facet i s) = facetHomotopy g f i (t, s)) ∧ (p (n+1)→ ∀ t, H (1, t) = x) ∧
       (f = ContinuousMap.const _ x→ ∀ t, H t = x) := by
 by_cases v : f = ContinuousMap.const _ x; subst f; refine ⟨ContinuousMap.const _ x, fun t => rfl, fun i t s => ?_, fun _ _ => rfl, fun _ _ => rfl⟩; exact (g.fixes_const n le_rfl _).symm
 obtain ⟨a, k, c, u⟩ := extend_boundary_homotopy f (boundaryHomotopy g f) (p := p) (by
   rintro ⟨x,i,t⟩; obtain ⟨x,rfl⟩:= (mem_range_facet x i).2 t; exact ((boundaryHomotopy_apply g f x 0 i).trans (g.at_zero n le_rfl _ _)).symm) (by
  rintro v ⟨x, i, t⟩; obtain ⟨x, rfl⟩ := (mem_range_facet x i).2 t; rw [boundaryHomotopy_apply]; exact g.at_one n le_rfl (w v) _ _) h
 refine ⟨a, k, fun i t s => (c _ ⟨_, facet_mem_boundary i s⟩).trans
     (boundaryHomotopy_apply g f s t i), u, fun p => (v p).elim⟩

include g in
lemma exists_succ (h : p (n+1)→ Vanishes x (n+1)) (w : p (n+1)→ p n) :
    Nonempty (SimplexHomotopies x p (n+1)) := by
 choose H a b c t using (fun f => exists_extension g f h w); let G : ∀ m, SingularSimplex X m→ C(I× Simplex m, X) := Function.update g.homotopy (n+1) H
 have e : G (n+1) = H := update_self ..; have r (i) (h : i ≤ n) : G i = g.homotopy i := update_of_ne (by omega : i ≠ n+1) ..
 refine ⟨G, ?_, ?_, ?_, ?_⟩
 · intro i v b x; by_cases l : i = n+1; subst i; rw [e]; exact a b x; rw [r i (by omega), g.at_zero i (by omega)]
 · intro i v c' f t'; by_cases l : i = n+1; subst i; rw [e]; exact c f c' t'; rw [r i (by omega), g.at_one i (by omega) c']
 · intro i v t'; by_cases u : i = n+1; subst i; rw [e]; exact t _ rfl t'; rw [r i (by omega), g.fixes_const i (by omega)]
 intro i v f u p y; by_cases l : i = n; subst i; rw [e, b f y u p, r n le_rfl]; rfl; rw [r (i+1) (by omega), r i (by omega)]; exact g.on_facet i (by omega) _ _ _ _
omit g
lemma exists_of_vanishes (h : ∀ i≤n,p i→ Vanishes x i) (w : ∀ i<n,p (i+1)→ p i) : Nonempty (SimplexHomotopies x p n):= by induction n with | zero=> exact exists_zero (h 0 le_rfl)| succ n ih=> exact ((ih (fun i b=> h i (by omega)) (fun i b=>w i (by omega))).some).exists_succ (h _ le_rfl) (w _ (by omega))

end SimplexHomotopies
end

end OAI.Topology.HomotopyGroup.Hurewicz

namespace OAI.Topology.HomotopyGroup.Hurewicz

open Set Function Filter _root_.Topology TopologicalSpace SingularHomology SingularHomology.Chains
  SimplexBoundary
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {n m : ℕ} {x : X} {p : ℕ → Prop}
namespace SimplexHomotopies
variable (t : SimplexHomotopies x p m)

private def endpoint (f : SingularSimplex X n) : SingularSimplex X n :=
  (t.homotopy n f).comp (ContinuousMap.prodMk (.const _ 1) (.id _))

section
variable (h : n+1 ≤ m) (v : p n)
include h v
private def basedEndpoint (f : SingularSimplex X (n+1)) : BasedSimplex x (n+1) where
 simplex := SimplexHomotopies.endpoint t f
 boundary_eq y w := by obtain ⟨i,v'⟩:=w; obtain ⟨y,rfl⟩:= (mem_range_facet y i).2 v'; exact (t.on_facet n h f 1 y i).trans (t.at_one n (by omega) v (f.comp (facet i)) y)

private lemma class_eq_basedEndpoint (f : BasedSimplex x (n+1)) :
    f.homotopyClass = (basedEndpoint t h v f.simplex).homotopyClass :=
  BasedSimplex.homotopyClass_eq_iff.mpr (by
   refine ⟨{ toContinuousMap := t.homotopy _ f.simplex
             map_zero_left := t.at_zero _ h _
             map_one_left _ := rfl
             prop' s:= fun x w=>?_ }⟩; obtain ⟨i,q⟩:=w; obtain ⟨x,rfl⟩:= (mem_range_facet _ i).2 q; exact ((t.on_facet n h _ s x i).trans (show t.homotopy n (f.simplex.comp (facet i)) (s,x)=_ from by rw [show f.simplex.comp (facet i)=ContinuousMap.const _ _ from ContinuousMap.ext (fun z=> f.boundary_eq (facet i z) (facet_mem_boundary ..))]; exact t.fixes_const n (by omega) _)).trans (f.boundary_eq _ (facet_mem_boundary ..)).symm)

end

include t in
theorem vanishes_of_homology (h : n+2 ≤ m) (e : n ≥ 1) (v : p n)
    (k : Subsingleton (Homology ℤ X (n+1))) :
    Vanishes x (n+1) := by
 have h' : n+1≤m:= by omega
 let := (BasedSimplex.fillingRelation x (n+1)).addCommGroup (by omega); let Z : Chains ℤ X (n+1) →ₗ[ℤ] BasedSimplex.HomotopyClasses x (n+1) := linearExtend (fun y => (basedEndpoint t h' v y).homotopyClass)
 have E : Z.comp (Chains.boundary ℤ (n+1)) = 0 := by
    apply Chains.hom_ext; intro y; let F : Fin (n+3) → BasedSimplex x (n+1) := fun i => basedEndpoint t h' v (y.comp (facet i)); have t' := BasedSimplex.alternating_sum_eq_zero x (n+1) (by omega) F (by exact ⟨SimplexHomotopies.endpoint t y, fun i => ContinuousMap.ext (fun x => t.on_facet _ h y 1 x i)⟩); rw [LinearMap.comp_apply, boundary_generator, map_sum]; unfold Z; simp_rw [map_smul, linearExtend_generator]; exact t'
 intro f; let V : BasedSimplex x (n+1) := BasedSimplex.const ..; have C : generator (R := ℤ) f.simplex - generator V.simplex ∈ (singularComplex ℤ X).cycles (n+1) := by
    rw [Complex.mem_cycles_succ]; change Chains.boundary ℤ n (generator (R := ℤ) f.simplex-generator V.simplex) = 0; rw [map_sub, sub_eq_zero, boundary_generator, boundary_generator]; refine Finset.sum_congr rfl (fun i t => ?_); rw [show f.simplex.comp (facet i) = V.simplex.comp (facet i) from ContinuousMap.ext (fun y => f.boundary_eq _ (facet_mem_boundary ..))]
 obtain ⟨z, H⟩ := Complex.subsingleton_homology_iff .. |>.1 k C
 refine BasedSimplex.homotopyClass_eq_iff.mp ?_; apply sub_eq_zero.mp; rw [class_eq_basedEndpoint t h' v f, class_eq_basedEndpoint t h' v V]; rw [show (basedEndpoint t h' v f.simplex).homotopyClass = Z (generator f.simplex) from (linearExtend_generator (fun q => BasedSimplex.homotopyClass (basedEndpoint t h' v q)) _).symm, show (basedEndpoint t h' v V.simplex).homotopyClass = Z (generator V.simplex) from (linearExtend_generator (fun q => BasedSimplex.homotopyClass (basedEndpoint t h' v q)) _).symm, ← map_sub, ← show Chains.boundary ℤ (n+1) z = (generator f.simplex - generator V.simplex) from H]; exact DFunLike.congr_fun E z

end SimplexHomotopies
variable [SimplyConnectedSpace X]
namespace LowDegree

lemma vanishes_zero : Vanishes x 0 := by
 intro f; let a : Simplex 0 := vertex 0; have : Subsingleton (Simplex 0) := inferInstanceAs (Subsingleton (↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1)))); let p : Path (f.simplex a) x := (PathConnectedSpace.joined ..).some;
 refine ⟨{ toContinuousMap := p.toContinuousMap.comp .fst
           map_zero_left t := ?_
           map_one_left _ := p.target
           prop' t := fun _ h => (boundary_zero ▸ h).elim }⟩; rw [Subsingleton.elim t a]; exact p.source

lemma mem_boundary_one (x : Simplex 1) :
    x ∈ SimplexBoundary.boundary 1 ↔ x = vertex 0 ∨ x = vertex 1 := by
 constructor; intro y; obtain ⟨i, y⟩ := y; obtain ⟨x, rfl⟩ := (SimplexBoundary.mem_range_facet x i).2 y; have : Subsingleton (Simplex 0) := inferInstanceAs (Subsingleton ↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1))); rw [Subsingleton.elim x (vertex 0), facet_vertex]; fin_cases i; exact Or.inr rfl; exact Or.inl rfl
 rintro (rfl|rfl); exact ⟨1,rfl⟩; exact ⟨0,rfl⟩

lemma vanishes_one : Vanishes x 1 := by
 intro f; let h := Endpoints.intervalHomeomorph; let g : Path x x := ⟨f.simplex.comp ⟨h.symm, h.symm.continuous⟩, by
   change f.simplex (h.symm 0)=_; rw [show h.symm 0=vertex 0 from (h.symm_apply_eq.mpr rfl)]; exact f.boundary_eq _ ⟨1,rfl⟩, by change f.simplex (h.symm 1)=_; rw [show h.symm 1=vertex 1 from (h.symm_apply_eq.mpr rfl)]; exact f.boundary_eq _ ⟨0,rfl⟩⟩
 obtain ⟨p⟩ :=
   Path.Homotopic.Quotient.eq.mp (show Path.Homotopic.Quotient.mk g = Path.Homotopic.Quotient.mk
       (.refl x) from Subsingleton.elim ..)
 have G(y:Simplex 1):f.simplex y=g (h y):= by change _= f.simplex (h.symm (h y)); rw [Homeomorph.symm_apply_apply]
 refine ⟨{ toContinuousMap := p.toHomotopy.toContinuousMap.comp (ContinuousMap.prodMk .fst (Endpoints.intervalSimplex.comp .snd))
           map_zero_left y := (p.map_zero_left _).trans (G y).symm
           map_one_left y := p.map_one_left (h y)
           prop' t := fun y u => ?_ }⟩
 change p (t,h y)=_; rw [f.boundary_eq y u]; rcases (mem_boundary_one y).1 u with k|k; rw [k]; exact p.source t; rw [k]; exact p.target t

end LowDegree

variable (x : X) (k : ∀ i, Subsingleton (Homology ℤ X (i+1)))
include k
lemma vanishing_of_acyclic : ∀ i, Vanishes x i := by
 intro n; induction n using Nat.strong_induction_on with | h n ih=>
   cases n with
   | zero=> exact LowDegree.vanishes_zero
   | succ n=>
     cases n with
     | zero=> exact LowDegree.vanishes_one
     | succ n=>
       have t : Nonempty (SimplexHomotopies x (fun i => i ≤ (n+1)) (n+3)) := SimplexHomotopies.exists_of_vanishes (fun i _ k => ih _ (by omega)) (fun i _ k => by exact Nat.le_trans (Nat.le_succ i) k); exact SimplexHomotopies.vanishes_of_homology t.some le_rfl (by omega) (by exact le_rfl) (k _)

lemma contractions_of_acyclic (n : ℕ) : Nonempty (SimplexHomotopies x (fun _ => True) n) :=
  SimplexHomotopies.exists_of_vanishes (fun i _t _ => vanishing_of_acyclic x k i)
    (fun _ _ _ => trivial)

end

end OAI.Topology.HomotopyGroup.Hurewicz

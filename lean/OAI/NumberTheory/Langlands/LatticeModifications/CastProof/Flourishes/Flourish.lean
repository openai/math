module

public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-!
# Counting generators

A little calculus of generating sets with bounded dimension range,
graded-linear over operations on the base.
-/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open AG

variable {C : Type 1} [Category.{1} C] [Limits.HasPullbacks C] [BM C] [Biv C]
  {D X Y Z : C} [Good X] [Good Y] [Good Z]

@[expose] def Flourishes (f : X ⟶ D) (lo hi : ℤ) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Fintype.card I = n) (g : I → CH X) (d : I → ℤ),
    (∀ i, g i ∈ grade X (d i)) ∧ (∀ i, lo ≤ d i ∧ d i ≤ hi) ∧
    ∀ m (x : CH X), x ∈ grade X m →
      ∃ c : I → A D, (∀ i, (c i).HasDegree (d i - m)) ∧ ∑ i, A.cap f (c i) (g i) = x

namespace Flourishes

variable {lo hi : ℤ} {n : ℕ} {f : X ⟶ D}

lemma zero [Subsingleton (CH X)] : Flourishes f lo hi 0 :=
  ⟨Empty, inferInstance, by simp, Empty.elim, Empty.elim, nofun, nofun,
    fun _ _ _ => ⟨Empty.elim, nofun, Subsingleton.elim ..⟩⟩

lemma one {x : CH X} {d : ℤ} (h : Duality x d) :
    Flourishes (𝟙 X) d d 1 := by
  refine ⟨Unit, inferInstance, by simp, fun _ => x, fun _ => d, fun _ => h.degree,
    fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  intro m y hy
  obtain ⟨a, rfl, ha⟩ := h.graded_surj (𝟙 X) hy
  exact ⟨fun _ => a, fun _ => ha, by simp [A.cap_id]⟩

lemma weaken (h : Flourishes f lo hi n) {lo' hi' : ℤ} (l : lo' ≤ lo) (u : hi ≤ hi') :
    Flourishes f lo' hi' n := by
  obtain ⟨I,_,rfl,g,d,gd,r,gen⟩ := h
  exact ⟨I,_,rfl,g,d,gd,fun i => ⟨l.trans (r i).1, (r i).2.trans u⟩,gen⟩

variable [GradeLaw C]

omit [Limits.HasPullbacks C] [Biv C] in
private lemma lift (F : CH X →ₗ[ℚ] CH Y) (s : ℤ)
    (mem : ∀ i x, x ∈ grade X i → F x ∈ grade Y (i+s))
    {m} {y} (hy : y ∈ grade Y m) (e : ∃ x, F x = y) :
    ∃ x ∈ grade X (m-s), F x = y := by
  obtain ⟨x,rfl⟩ := e
  refine ⟨_,(GradeLaw.split X).proj_mem (m-s) x,?_⟩
  rw [(GradeLaw.split X).map_proj' (GradeLaw.split Y) F (· + s) (by
    intro i j h; exact add_right_cancel h) mem, sub_add_cancel,
    (GradeLaw.split Y).proj_self hy]

/-- Transport a generating set through a graded surjection. -/
lemma transfer (h : Flourishes f lo hi n) {f' : Y ⟶ D} (F : CH X →ₗ[ℚ] CH Y)
    (s : ℤ)
    (mem : ∀ i x, x ∈ grade X i → F x ∈ grade Y (i+s))
    (natur : ∀ a x, F (A.cap f a x) = A.cap f' a (F x))
    (surj : Function.Surjective F) :
    Flourishes f' (lo+s) (hi+s) n := by
  obtain ⟨I,_,rfl,g,d,gd,r,gen⟩ := h
  refine ⟨I,_,rfl,F ∘ g,fun i => d i + s,fun i => mem _ _ (gd i),fun i => ?_,?_⟩
  · specialize r i
    dsimp
    omega
  intro m y hy
  obtain ⟨x,hx,rfl⟩ := lift _ _ mem hy (surj _)
  obtain ⟨a,ad,rfl⟩ := gen _ _ hx
  refine ⟨a,fun i => ?_, by simp only [map_sum,natur,Function.comp_apply]⟩
  simpa only [sub_sub_eq_add_sub] using ad i

lemma eval {g : Y ⟶ X} {α : Op g} {s : ℤ} (h : Flourishes f lo hi n)
    (deg : α.HasDegree (-s)) (surj : Function.Surjective α.eval) :
    Flourishes (g ≫ f) (lo+s) (hi+s) n :=
  h.transfer α.eval _ (fun _ _ hx => by simpa using deg.eval hx)
    (A.act_cap α (.id_horiz g) f) surj

lemma equiv {g : Y ⟶ X} (e : BEquiv g) :
    Flourishes (g ≫ f) lo hi n ↔ Flourishes f lo hi n := by
  constructor
  · intro h
    simpa only [add_zero] using h.transfer (f' := f) (push g) 0
      (fun _ _ hy => by simpa using push_grade e.proper hy)
      (fun a y => (A.cap_push e.proper f a y).symm)
      (e.bijective (.id_horiz g)).2
  · intro h
    have : e.op.HasDegree (-0) := by simpa using e.op_degree
    simpa using h.eval this (Op.equiv_universal e).eval.2

omit [Limits.HasPullbacks C] [Biv C] in
private lemma lift₀ (F : CH X →ₗ[ℚ] CH Y)
    (mem : ∀ i x, x ∈ grade X i → F x ∈ grade Y i)
    {m} {y} (hy : y ∈ grade Y m) (e : ∃ x, F x = y) :
    ∃ x ∈ grade X m, F x = y := by
  simpa only [sub_zero] using lift F 0 (by simpa using mem) hy e

/-- Generator bound adds across a localization. -/
lemma loc {g : Y ⟶ X} {j : Z ⟶ X} {r : ℕ} {α : Op j}
    (pg : BProper g) (deg : α.HasDegree 0) (surj : Function.Surjective α.eval)
    (ex : ∀ x, α.eval x = 0 → ∃ y, push g y = x)
    (hy : Flourishes (g ≫ f) lo hi n)
    (hz : Flourishes (j ≫ f) lo hi r) :
    Flourishes f lo hi (n+r) := by
  obtain ⟨I,_,rfl,y,d,yd,dy,geny⟩ := hy
  obtain ⟨J,_,rfl,z,e,ze,ez,genz⟩ := hz
  have mem (i x) (hx : x ∈ grade X i) : α.eval x ∈ grade Z i := by simpa using deg.eval hx
  choose w hw ew using fun i => lift₀ _ mem (ze i) (surj _)
  refine ⟨I ⊕ J,inferInstance,Fintype.card_sum,Sum.elim (fun i => push g (y i)) w,
    Sum.elim d e, ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact push_grade pg (yd i)
    · exact hw i
  · rintro (i|i)
    · exact dy i
    · exact ez i
  intro m x hx
  obtain ⟨c,hc,ec⟩ := genz _ _ (mem m x hx)
  let b := ∑ i, A.cap f (c i) (w i)
  have sub : x - b ∈ grade X m := by
    refine (grade X m).sub_mem hx (Submodule.sum_mem _ fun i _ => ?_)
    simpa using (hc i).cap f (hw i)
  have ker : α.eval (x - b) = 0 := by
    have natural (a t) : α.eval (A.cap f a t) = A.cap (j ≫ f) a (α.eval t) :=
      A.act_cap α (.id_horiz j) f a t
    simp only [b,map_sub,map_sum,natural,ew,ec,sub_self]
  obtain ⟨t,ht,et⟩ := lift₀ _ (fun _ _ => push_grade pg) sub (ex _ ker)
  obtain ⟨a,ha,rfl⟩ := geny _ _ ht
  refine ⟨Sum.elim a c, ?_, ?_⟩
  · rintro (i|i)
    · exact ha i
    · exact hc i
  · rw [Fintype.sum_sum_type]
    dsimp
    simp_rw [A.cap_push pg, ← map_sum, et]
    exact sub_add_cancel x b

end Flourishes
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof

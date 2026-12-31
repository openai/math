module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Pad

/-!
# Quotient lattice by an order ideal
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

variable {G : Type} [AddCommGroup G] [Lattice G]

/-- Order ideal. -/
structure Solid (G : Type) [AddCommGroup G] [Lattice G] where
  sub : AddSubgroup G
  mono : ∀ {x y : G}, x ∈ sub → |y| ≤ |x| → y ∈ sub

namespace Solid
variable (S : Solid G)

/-- Quotient lattice. -/
def Q := G ⧸ S.sub
deriving AddCommGroup

/-- Quotient map. -/
def mkQ : G →+ S.Q := QuotientAddGroup.mk' S.sub

theorem surj : Function.Surjective S.mkQ := QuotientAddGroup.mk'_surjective _

theorem eq_zero {x} : S.mkQ x = 0 ↔ x ∈ S.sub := QuotientAddGroup.eq_zero_iff _


theorem eq_iff {x y} : S.mkQ x = S.mkQ y ↔ x-y ∈ S.sub := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]

local instance : Max S.Q :=
  ⟨fun x y => S.mkQ ((S.surj x).choose ⊔ (S.surj y).choose)⟩

local instance : Min S.Q := ⟨fun x y => -((-x) ⊔ (-y))⟩

variable [IsOrderedAddMonoid G]

lemma sup_eq {x y} (z) (h : S.mkQ x = S.mkQ y) :
    S.mkQ (x ⊔ z) = S.mkQ (y ⊔ z) :=
  S.eq_iff.mpr (S.mono (S.eq_iff.mp h) (abs_sup_sub_sup_le_abs ..))

lemma max_eq (x y) : S.mkQ x ⊔ S.mkQ y = S.mkQ (x ⊔ y) := by
  change S.mkQ (_ ⊔ _) = _
  rw [S.sup_eq _ (S.surj _).choose_spec,sup_comm,S.sup_eq _ (S.surj _).choose_spec,sup_comm]

lemma min_eq (x y) : S.mkQ x ⊓ S.mkQ y = S.mkQ (x ⊓ y) := by
  change -((-S.mkQ x) ⊔ (-S.mkQ y)) = _
  rw [← map_neg,← map_neg,max_eq,← neg_inf,map_neg,neg_neg]


instance : Lattice S.Q := by
  refine Lattice.mk' ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x y
    obtain ⟨x,rfl⟩ := S.surj x
    obtain ⟨y,rfl⟩ := S.surj y
  · rw [max_eq,max_eq,sup_comm]
  · intro z; obtain ⟨z,rfl⟩ := S.surj z; rw [max_eq,max_eq,max_eq,max_eq,sup_assoc]
  · rw [min_eq,min_eq,inf_comm]
  · intro z; obtain ⟨z,rfl⟩ := S.surj z; rw [min_eq,min_eq,min_eq,min_eq,inf_assoc]
  · rw [min_eq,max_eq,sup_inf_self]
  · rw [max_eq,min_eq,inf_sup_self]

lemma mk_sup (x y) : S.mkQ (x ⊔ y) = S.mkQ x ⊔ S.mkQ y := (S.max_eq ..).symm

lemma mk_inf (x y) : S.mkQ (x ⊓ y) = S.mkQ x ⊓ S.mkQ y := (S.min_eq ..).symm

instance : IsOrderedAddMonoid S.Q where
  add_le_add_left x y h z := by
    obtain ⟨x,rfl⟩ := S.surj x
    obtain ⟨y,rfl⟩ := S.surj y
    obtain ⟨z,rfl⟩ := S.surj z
    rw [← sup_eq_right, ← map_add, ← map_add, ← mk_sup, ← sup_add, map_add,
      mk_sup, sup_eq_right.mpr h, ← map_add]

lemma mk_abs (x) : S.mkQ |x| = |S.mkQ x| := by rw [abs, mk_sup,map_neg]; rfl

lemma mk_mono : Monotone S.mkQ :=
  fun _ _ h => sup_eq_right.mp (by rw [← mk_sup,sup_eq_right.mpr h])

end Solid

namespace TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t : P.Tile} {I : Type}
  (T : TilePrices A)

/-- Vanishing sequences. -/
def ideal (s : P.Tile) (l : Filter I) : Solid (I → Trop k (A.F s)) where
  sub :=
    { carrier := {x | Tendsto (fun i => T.val s |x i|) l (𝓝 0)}
      zero_mem' := by simp [tendsto_const_nhds]
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred] at *
        have h := hx.add hy
        rw [add_zero] at h
        refine squeeze_zero (fun _ => (T.val s).nonneg (abs_nonneg _)) (fun i => ?_) h
        rw [← map_add]; exact (T.val s).mono (abs_add_le ..)
      neg_mem' := by
        intro x hx
        simpa using hx }
  mono hx h := squeeze_zero (fun _ => (T.val s).nonneg (abs_nonneg _))
    (fun i => (T.val s).mono (h i)) hx

/-- Sequence lattice. -/
abbrev Space (s : P.Tile) (l : Filter I) := (T.ideal s l).Q

/-- Sequence class. -/
def stamp (s : P.Tile) (l : Filter I) : (I → Trop k (A.F s)) →+ T.Space s l :=
  (T.ideal s l).mkQ

lemma stamp_zero {l : Filter I} {x} : T.stamp s l x = 0 ↔
    Tendsto (fun i => T.val s |x i|) l (𝓝 0) := Solid.eq_zero _

variable (s) (l : Filter I)

lemma stamp_surj : Function.Surjective (T.stamp s l) := Solid.surj _

lemma stamp_sup (x y) : T.stamp s l (x ⊔ y) = T.stamp s l x ⊔ T.stamp s l y :=
  Solid.mk_sup ..

lemma stamp_inf (x y) : T.stamp s l (x ⊓ y) = T.stamp s l x ⊓ T.stamp s l y :=
  Solid.mk_inf ..

lemma stamp_abs (x) : T.stamp s l |x| = |T.stamp s l x| := Solid.mk_abs ..

lemma stamp_mono : Monotone (T.stamp s l) := Solid.mk_mono ..

lemma stamp_le {x y} : T.stamp s l x ≤ T.stamp s l y ↔
    Tendsto (fun i => T.val s ((x i - y i) ⊔ 0)) l (𝓝 0) := by
  rw [← sub_nonpos,← sup_eq_right,← map_sub,← map_zero (T.stamp s l),← stamp_sup,map_zero,stamp_zero]
  simp only [Pi.sup_apply,Pi.sub_apply,Pi.zero_apply,abs_of_nonneg le_sup_right]

lemma stamp_le_of {x y} (h : ∀ᶠ i in l, x i ≤ y i) : T.stamp s l x ≤ T.stamp s l y := by
  refine (T.stamp_le _ _).mpr (tendsto_const_nhds.congr' (h.mono (fun i hi => ?_)))
  dsimp; rw [sup_eq_right.mpr (sub_nonpos.mpr hi),map_zero]

instance : Subsingleton (T.Space ⊥ l) where
  allEq a b := by
    obtain ⟨x,hx⟩ := T.stamp_surj _ _ (a-b)
    rw [← sub_eq_zero,← hx,stamp_zero]
    simp [tendsto_const_nhds]

variable {s l}

/-- Restriction to subtiles. -/
def cut (h : t ≤ s) : T.Space s l →+ T.Space t l :=
  QuotientAddGroup.lift _ {
    toFun := fun x => T.stamp t l (fun i => A.resT h (x i))
    map_zero' := by simp; exact map_zero _
    map_add' x y := by simp_rw [Pi.add_apply,map_add,← map_add (T.stamp t l)]; rfl }
    (by
      intro x hx
      apply (T.stamp_zero).mpr
      exact squeeze_zero (fun _ => (T.val t).nonneg (abs_nonneg _))
        (fun i => by rw [← Trop.map_abs]; exact T.mono (abs_nonneg _) _) hx)

lemma cut_stamp (h : t ≤ s) (x) :
    T.cut h (T.stamp s l x) = T.stamp t l (fun i => A.resT h (x i)) := rfl

variable {u : P.Tile}

@[simp] lemma cut_id (x : T.Space s l) : T.cut le_rfl x = x := by
  obtain ⟨x,rfl⟩ := T.stamp_surj _ _ x
  rw [cut_stamp]; simp only [A.resT_id]

lemma cut_cut (h : t ≤ s) (g : u ≤ t) (x : T.Space s l) :
    T.cut g (T.cut h x) = T.cut (g.trans h) x := by
  obtain ⟨x,rfl⟩ := T.stamp_surj _ _ x
  simp only [cut_stamp,A.resT_resT]

lemma cut_sup (h : t ≤ s) (x y : T.Space s l) :
    T.cut h (x ⊔ y) = T.cut h x ⊔ T.cut h y := by
  obtain ⟨x,rfl⟩ := T.stamp_surj _ _ x
  obtain ⟨y,rfl⟩ := T.stamp_surj _ _ y
  simp only [← stamp_sup,cut_stamp,Pi.sup_apply,Atlas.resT,Trop.map_sup]
  rfl

lemma cut_abs (h : t ≤ s) (x : T.Space s l) : T.cut h |x| = |T.cut h x| := by
  rw [abs,cut_sup,map_neg];rfl

lemma cut_mono (h : t ≤ s) : Monotone (T.cut (l := l) h) :=
  fun _ _ h => sup_eq_right.mp (by rw [← cut_sup,sup_eq_right.mpr h])

lemma glue_eq (d : Split s t u) {x y : T.Space s l}
    (ht : T.cut d.left x = T.cut d.left y)
    (hu : T.cut d.right x = T.cut d.right y) : x = y := by
  obtain ⟨z,hz⟩ := T.stamp_surj _ _ (x-y)
  rw [← sub_eq_zero,← hz,stamp_zero]
  rw [← sub_eq_zero,← map_sub,← hz,cut_stamp,stamp_zero] at ht hu
  have h := ht.add hu
  rw [add_zero] at h
  refine h.congr (fun i => ?_)
  rw [T.split d,← Trop.map_abs,← Trop.map_abs]

lemma glue_le (d : Split s t u) {x y : T.Space s l}
    (ht : T.cut d.left x ≤ T.cut d.left y)
    (hu : T.cut d.right x ≤ T.cut d.right y) : x ≤ y := by
  rw [← sup_eq_right]; apply T.glue_eq d <;> rw [cut_sup] <;> exact sup_eq_right.mpr ‹_›

lemma glue_space (d : Split s t u) (x : T.Space t l) (y : T.Space u l) :
    ∃ z, T.cut d.left z = x ∧ T.cut d.right z = y := by
  obtain ⟨x,rfl⟩ := T.stamp_surj _ _ x
  obtain ⟨y,rfl⟩ := T.stamp_surj _ _ y
  choose z hx hy using fun i => A.glueT d (x i) (y i)
  exact ⟨T.stamp _ _ z,by simp only [cut_stamp,hx],by simp only [cut_stamp,hy]⟩

end TilePrices
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured

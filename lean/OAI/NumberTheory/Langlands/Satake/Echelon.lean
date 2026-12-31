module

public import OAI.NumberTheory.Langlands.Satake.Cell

/-!
# Triangular parametrization of residue subspaces

For a subspace of column vectors we get a pivot set (here indexed by its
complement `J`) and a unique triangular shear carrying the coordinate plane
onto it, parametrized by pairs `i < j` crossing from `J` to its complement.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Finset Module

namespace OAI.NumberTheory.Langlands.Satake

variable {n : ℕ}

/-- Pairs crossing from J to its complement. -/
def pairs (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ∈ J ∧ p.2 ∉ J ∧ p.1 < p.2

@[simp]
lemma mem_pairs {J : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ pairs J ↔ p.1 ∈ J ∧ p.2 ∉ J ∧ p.1 < p.2 := by
  simp [pairs]

section Shear

variable {J : Finset (Fin n)} {R : Type} [CommRing R]

def shearing (t : pairs J → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if h : (i,j) ∈ pairs J then t ⟨(i,j),h⟩ else 0

lemma shearing_eq_zero (t : pairs J → R) {i j} (h : (i,j) ∉ pairs J) :
    shearing t i j = 0 := dite_eq_right h

lemma shearing_sq (t : pairs J → R) : shearing t * shearing t = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : k ∈ J
  · rw [shearing_eq_zero t (by simp [h]), zero_mul]
  · rw [shearing_eq_zero t (i := k) (by simp [h]), mul_zero]

/-- Upper unipotent shear for echelon coordinates. -/
def shear (t : pairs J → R) : MGL n R where
  val := 1 + shearing t
  inv := 1 - shearing t
  val_inv := by simp [add_mul, mul_sub, shearing_sq]
  inv_val := by simp [sub_mul, mul_add, shearing_sq]

lemma shear_apply (t : pairs J → R) (i j) :
    (shear t).val i j = (if i = j then 1 else 0) +
      if h : (i,j) ∈ pairs J then t ⟨(i,j),h⟩ else 0 := by
  simp only [shear, Matrix.add_apply, Matrix.one_apply, shearing, Matrix.of_apply]

lemma map_shear {S : Type} [CommRing S] (f : R →+* S) (t : pairs J → R) :
    MGL.map f (shear t) = shear fun p => f (t p) := by
  ext i j
  change f _ = _
  simp only [shear_apply, map_add, apply_ite f, apply_dite f, map_zero, map_one]

end Shear

namespace Echelon

variable {k : Type} [Field k] (W : Submodule k (Fin n → k))

open Classical in
/-- Missing pivots. -/
def miss : Finset (Fin n) :=
  univ.filter fun i => ∀ v ∈ W, (∀ j > i, v j = 0) → v i = 0

lemma mem_miss {i} :
    i ∈ miss W ↔ ∀ v ∈ W, (∀ j > i, v j = 0) → v i = 0 := by
  simp [miss]

lemma zero_at {v} (hv : v ∈ W) (i : Fin n)
    (h : ∀ j ≥ i, j ∉ miss W → v j = 0) : v i = 0 := by
  induction i using (show WellFounded ((· > ·) : Fin n → _ → _) from wellFounded_gt).induction
  rename_i i ih
  by_cases hi : i ∈ miss W
  · exact (mem_miss W).mp hi v hv fun j hj =>
      ih j hj fun _ hk => h _ (le_trans hj.le hk)
  · exact h i le_rfl hi

lemma ext {v v'} (hv : v ∈ W) (hv' : v' ∈ W)
    (h : ∀ i ∉ miss W, v i = v' i) : v = v' :=
  sub_eq_zero.mp <| funext fun i =>
    zero_at W (W.sub_mem hv hv') i fun j _ hj => sub_eq_zero.mpr (h j hj)

lemma exists_proj (x : Fin n → k) : ∃ v ∈ W, ∀ i ∉ miss W, v i = x i := by
  suffices ∀ m ≤ n, ∃ v ∈ W, ∀ i ∉ miss W, m ≤ i.val → v i = x i by
    obtain ⟨v, hv, h⟩ := this 0 (Nat.zero_le _)
    exact ⟨v, hv, fun i hi => h i hi (Nat.zero_le _)⟩
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨0, W.zero_mem, fun i _ hi => (i.isLt.not_ge hi).elim⟩
  | of_succ m hm ih =>
    let i : Fin n := ⟨m,hm⟩
    obtain ⟨v, hv, h⟩ := ih
    by_cases hi : i ∈ miss W
    · refine ⟨v, hv, fun j hj hj' => h j hj ?_⟩
      exact (show i < j from lt_of_le_of_ne hj' (ne_of_mem_of_not_mem hi hj))
    rw [mem_miss] at hi
    push Not at hi
    obtain ⟨w, hw, hwj, hwi⟩ := hi
    refine ⟨v + ((x i - v i) / w i) • w, W.add_mem hv (W.smul_mem _ hw),
      fun j hj (hj' : i ≤ j) => ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hj'.eq_or_lt with he|hlt
    · rw [← he, div_mul_cancel₀ _ hwi, add_sub_cancel]
    · rw [hwj _ hlt, mul_zero, add_zero, h _ hj hlt]

lemma finrank_add :
    finrank k W + (miss W).card = n := by
  let B := (miss W)ᶜ
  let p : W →ₗ[k] (B → k) := {
    toFun v i := v.val i.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hp : Function.Bijective p := by
    constructor
    · exact fun v v' h => Subtype.ext (ext W v.prop v'.prop fun i hi =>
        congrFun h ⟨i, mem_compl.mpr hi⟩)
    · intro x
      obtain ⟨v, hv, h⟩ := exists_proj W (fun i => if hi : i ∈ B then x ⟨i,hi⟩ else 0)
      exact ⟨⟨v,hv⟩, funext fun i => (h i (mem_compl.mp i.prop)).trans (dite_eq_left i.prop)⟩
  rw [(LinearEquiv.ofBijective p hp).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe]
  simp [B, card_compl_add_card]

/-- The coordinate plane, vanishing on J. -/
def plane (k : Type) [Field k] (J : Finset (Fin n)) : Submodule k (Fin n → k) where
  carrier := {v | ∀ i ∈ J, v i = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw i hi := by rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
  smul_mem' _ _ hv i hi := by rw [Pi.smul_apply, hv i hi, smul_zero]

lemma single_mem_plane {J : Finset (Fin n)} {j} (hj : j ∉ J) :
    Pi.single j 1 ∈ plane k J :=
  fun _ hi => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj) _

variable {J : Finset (Fin n)} (t : pairs J → k)

/-- Subspace in the echelon cell. -/
def graph : Submodule k (Fin n → k) :=
  (plane k J).map (shear t).val.mulVecLin

lemma col_mem {j} (hj : j ∉ J) :
    (fun i => (shear t).val i j) ∈ graph t := by
  refine ⟨_, single_mem_plane hj, ?_⟩
  ext
  simp

lemma miss_graph : miss (graph t) = J := by
  ext i
  rw [mem_miss]
  constructor
  · intro h
    by_contra hi
    have he := h _ (col_mem t hi) fun j hj => by
      simp [shear_apply, hj.ne', hj.not_gt]
    simp [shear_apply] at he
  · rintro hi _ ⟨v, hv, rfl⟩
    change ((∀ j > i, ((1 + shearing t) *ᵥ v) j = 0) →
      ((1 + shearing t) *ᵥ v) i = 0)
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply]
    intro h
    rw [hv i hi, zero_add]
    change ∑ j, shearing t i j * v j = 0
    apply sum_eq_zero
    intro j _
    by_cases hp : (i,j) ∈ pairs J
    · obtain ⟨-, hj, hlt⟩ := mem_pairs.mp hp
      have hz : (shearing t *ᵥ v) j = 0 := by
        change ∑ r, shearing t j r * v r = 0
        exact sum_eq_zero fun _ _ => by rw [shearing_eq_zero t (by simp [hj]), zero_mul]
      rw [show v j = 0 by simpa only [hz, add_zero] using h j hlt, mul_zero]
    · rw [shearing_eq_zero t hp, zero_mul]

lemma graph_injective : Function.Injective (graph (k := k) (J := J)) := by
  intro t t' h
  ext ⟨⟨i,j⟩,hp⟩
  obtain ⟨-, hj, -⟩ := mem_pairs.mp hp
  have he : (fun i => (shear t).val i j) = fun i => (shear t').val i j := by
    refine ext _ (col_mem t hj) (h.symm ▸ col_mem t' hj) ?_
    rw [miss_graph]
    intro l hl
    simp [shear_apply, hl]
  have := congrFun he i
  simpa only [shear_apply, dite_eq_left hp, add_right_inj] using this

lemma graph_le (h : ∀ j ∉ J, (fun i => (shear t).val i j) ∈ W) :
    graph t ≤ W := by
  rintro _ ⟨v, hv, rfl⟩
  have he : (shear t).val.mulVecLin v =
      ∑ j, v j • fun i => (shear t).val i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ∈ J
  · rw [hv j hj, zero_smul]
    exact W.zero_mem
  · exact W.smul_mem _ (h j hj)

lemma exists_graph : ∃ t : pairs (miss W) → k, graph t = W := by
  choose v hv hproj using fun j => exists_proj W (fun i => if i = j then 1 else 0)
  let t : pairs (miss W) → k := fun p => v p.val.2 p.val.1
  refine ⟨t, Submodule.eq_of_le_of_finrank_eq (graph_le W t ?_) ?_⟩
  · intro j hj
    suffices (fun i => (shear t).val i j) = v j by rw [this]; exact hv j
    ext i
    rw [shear_apply]
    by_cases hi : i ∈ miss W
    · have hne := ne_of_mem_of_not_mem hi hj
      rw [ite_eq_right hne, zero_add]
      rcases hne.lt_or_gt with hlt|hgt
      · exact dite_eq_left (mem_pairs.mpr ⟨hi,hj,hlt⟩)
      · rw [dite_eq_right (by simp [hgt.not_gt])]
        refine (zero_at W (hv j) i fun l hl hl' => ?_).symm
        rw [hproj j l hl', ite_eq_right (lt_of_lt_of_le hgt hl).ne']
    · rw [dite_eq_right (by simp [hi]), add_zero, hproj j i hi]
  · have hd := finrank_add (graph t)
    rw [miss_graph] at hd
    exact Nat.add_right_cancel (hd.trans (finrank_add W).symm)

end Echelon

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

open Echelon

/-- The r-subsets. -/
abbrev subsets (n r : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard r

lemma mem_subsets {J : Finset (Fin n)} : J ∈ subsets n r ↔ J.card = r := by
  simp [subsets]

/-- Summation index for echelon cells. -/
abbrev Ech (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (r : ℕ) :=
  Σ J : subsets n r, pairs J.val → resField K

/-- Parametrize minuscule cells by triangular representatives. -/
def param : Ech n K r ≃ Cell n K r :=
  Equiv.ofBijective (fun p => ⟨graph p.2, by
    have hd := finrank_add (graph p.2)
    rwa [miss_graph, mem_subsets.mp p.1.prop] at hd⟩) (by
    constructor
    · rintro ⟨J,t⟩ ⟨J',t'⟩ h
      have hg : graph t = graph t' := congrArg Cell.sub h
      have hJ : J = J' := Subtype.ext (by rw [← miss_graph t, ← miss_graph t', hg])
      subst J'
      rw [graph_injective hg]
    · intro W
      obtain ⟨t, ht⟩ := exists_graph W.sub
      have hm := Nat.add_left_cancel ((finrank_add W.sub).trans W.rk.symm)
      exact ⟨⟨⟨_,mem_subsets.mpr hm⟩,t⟩, Cell.ext ht⟩)

end OAI.NumberTheory.Langlands.Satake

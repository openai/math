module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Floor

/-!
# Pool construction
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

namespace Forest

/-- A row feature vector: an invertible entry at itself, few lower-height
entries, zero elsewhere. Recursive constructor so a fresh feature has a
coordinate by construction. The flag and value are free labels. -/
inductive Address (M : ModeAlg) (α : Type) where
  | node (p : Bool) (v : α) (diag : M.Matˣ) {n : ℕ}
    (tail : Fin n → M.Mat) (child : Fin n → Address M α)

variable {α : Type}

namespace Address

variable {M}

def height : Address M α → ℕ
  | node _ _ _ _ child => (Finset.univ.sup (fun i => height (child i))) + 1

lemma height_lt (p v d) {n : ℕ} (tail) (child : Fin n → Address M α) (i) :
    height (child i) < height (node p v d tail child) := by
  rw [height]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => height (child j)) (Finset.mem_univ i))

def perm : Address M α → Bool
  | node p _ _ _ _ => p

def value : Address M α → α
  | node _ v _ _ _ => v

open Classical in
def feature : Address M α → Address M α → M.Mat
  | node p v d tail child, a =>
    if a = node p v d tail child then d.val
    else ∑ i, if child i = a then tail i else 0

open Classical in
def footprint : Address M α → Finset (Address M α)
  | node p v d tail child =>
    insert (node p v d tail child) (Finset.univ.image child)

lemma self_mem (a : Address M α) : a ∈ a.footprint := by
  classical
  cases a
  simp [footprint]

lemma unit_feature (a : Address M α) : IsUnit (a.feature a) := by
  cases a
  simp [feature]

lemma height_lt_of_mem {a b : Address M α} (h : a ∈ b.footprint) (hne : a ≠ b) :
    a.height < b.height := by
  classical
  cases b
  simp [footprint, hne] at h
  obtain ⟨_, rfl⟩ := h
  exact height_lt ..

lemma feature_zero {a b : Address M α} (h : a ∉ b.footprint) : b.feature a = 0 := by
  classical
  cases b
  simp [footprint] at h
  simp [feature, h.1, h.2]

end Address

def gram : M.Sq (Address M α) :=
  of fun a b => ∑ c ∈ a.footprint, a.feature c * star (b.feature c)

variable [Fintype κ]

/-- A list of feature coordinates covering the support of a row. -/
def Full (S : κ → Address M α) (a : Address M α) : Prop :=
  ∀ b ∈ a.footprint, b ∈ Set.range S

def rows (S : κ → Address M α) (l : ι → Address M α) : M.Rect ι κ :=
  of fun i j => (l i).feature (S j)

variable {M} {S : κ → Address M α}

lemma gram_eq {l : ι → Address M α} (r : τ → Address M α)
    (hinj : Function.Injective S) (h : ∀ i, Full M S (l i)) :
    (gram M).submatrix l r = rows M S l * (rows M S r)ᴴ := by
  classical
  ext i j : 1
  change ∑ c ∈ (l i).footprint, _ =
    ∑ k, (l i).feature (S k) * star ((r j).feature (S k))
  have hf : (l i).footprint ⊆ Finset.univ.image S := by
    intro b hb
    simpa using h i b hb
  rw [Finset.sum_subset hf, Finset.sum_image hinj.injOn]
  intro c _ hc
  rw [Address.feature_zero hc, zero_mul]

variable [Fintype ι] {l : ι → Address M α}

lemma exists_full (l : ι → Address M α) :
    ∃ n, ∃ S : Fin n → Address M α, Function.Injective S ∧ ∀ i, Full M S (l i) := by
  classical
  let f := Finset.univ.biUnion (fun i => (l i).footprint)
  let e := Fintype.equivFin ↥f
  refine ⟨_, Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro i b hb
  have hm : b ∈ f := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩
  exact ⟨e ⟨b, hm⟩, by simp⟩

omit [Fintype κ] in
lemma total_rows (hl : Function.Injective l) (hs : ∀ i, Full M S (l i))
    {x : M.Probe ι} (hx : x ≠ 0) :
    (rows M S l)ᴴ *ᵥ x ≠ 0 := by
  classical
  let t := Finset.univ.filter (fun i => x i ≠ 0)
  have ht : t.Nonempty := by
    by_contra he
    apply hx
    funext i
    by_contra hn
    exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
  obtain ⟨i, hi, hmax⟩ := t.exists_max_image (fun i => (l i).height) ht
  obtain ⟨k, hk⟩ := hs i _ (l i).self_mem
  intro hz
  have h := congrFun hz k
  change ∑ j, star ((l j).feature (S k)) * x j = 0 at h
  rw [hk, Finset.sum_eq_single i] at h
  · apply (Finset.mem_filter.mp hi).2
    exact (l i).unit_feature.star.mul_left_cancel (h.trans (mul_zero _).symm)
  · intro j _ hji
    by_cases hj : x j = 0
    · rw [hj, mul_zero]
    · have hm : l i ∉ (l j).footprint := fun hmem =>
        (hmax j (by simp [t, hj])).not_gt
          (Address.height_lt_of_mem hmem (hl.ne hji.symm))
      rw [Address.feature_zero hm, star_zero, zero_mul]
  · simp

lemma pd_gram (hl : Function.Injective l) : M.PD ((gram M).submatrix l l) := by
  obtain ⟨n, S, hi, hs⟩ := exists_full l
  rw [gram_eq l hi hs]
  refine M.pd_of_square (M.psd_gram _).hermitian ?_
  intro x hx
  rw [M.eval_apply, Matrix.mul_assoc, M.tr_mul_comm]
  have h := total_rows hl hs hx
  have hp := (M.psd_square _).tr_pos ((M.square_eq_zero _).not.mpr h)
  rwa [M.square_mulVec, sandwich_apply, conjTranspose_conjTranspose] at hp

omit [Fintype ι] in
lemma make_node {n : ℕ} {S : Fin n → Address M α}
    (hi : Function.Injective S) (hs : ∀ i, Full M S (l i))
    (p : Bool) (v : α)
    (D : M.Rect Unit (Fin n)) (G : M.Sq Unit)
    (hg : IsUnit (G () ())) :
    ∃ a : Address M α, a.perm = p ∧ a.value = v ∧ (∀ i, l i ≠ a) ∧
      let R := fromBlocks (rows M S l) 0 D G
      let j := Sum.elim l (fun _ : Unit => a)
      (gram M).submatrix j j = R * Rᴴ := by
  classical
  let a := Address.node p v hg.unit (D ()) S
  have hne (i) : S i ≠ a := fun he =>
    (Address.height_lt p v hg.unit (D ()) S i).ne (congrArg Address.height he)
  have hnew (i) : a ∉ (l i).footprint := by
    intro hm
    obtain ⟨k, hk⟩ := hs i a hm
    exact hne k hk
  refine ⟨a, rfl, rfl, fun i he => hnew i (he ▸ (l i).self_mem), ?_⟩
  intro R j
  let S' := Sum.elim S (fun _ : Unit => a)
  have hi' : Function.Injective S' := by
    rintro (i|i) (k|k) t
    · exact congrArg _ (hi t)
    · exact False.elim (hne _ t)
    · exact False.elim (hne _ t.symm)
    · rfl
  have hs' : ∀ i, Full M S' (j i) := by
    rintro (i|_) b hb
    · obtain ⟨k, hk⟩ := hs i b hb
      exact ⟨Sum.inl k, hk⟩
    · simp [j, a, Address.footprint] at hb
      rcases hb with rfl|⟨k, rfl⟩
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
  have eq : rows M S' j = R := by
    ext (i|i) (k|k) : 1
    · rfl
    · exact Address.feature_zero (hnew i)
    · change a.feature (S k) = D () k
      rw [show a = Address.node p v hg.unit (D ()) S from rfl,
        Address.feature, ite_eq_right (hne k)]
      simp [hi.eq_iff]
    · change a.feature a = G () ()
      simp [a, Address.feature]
  rw [gram_eq _ hi' hs', eq]

lemma extend_one (p : Bool) (v : α) {A : M.Sq ι} {B : M.Rect ι Unit}
    {C : M.Sq Unit} (h : M.PD (M.attach A B C))
    (ha : (gram M).submatrix l l = A) :
    ∃ a : Address M α, a.perm = p ∧ a.value = v ∧ (∀ i, l i ≠ a) ∧
      let j := Sum.elim l (fun _ : Unit => a)
      (gram M).submatrix j j = M.attach A B C := by
  classical
  obtain ⟨n, S, hi, hs⟩ := exists_full l
  let R := rows M S l
  have hR : R * Rᴴ = A := (gram_eq l hi hs).symm.trans ha
  let T := M.inv A * B
  let D := Tᴴ * R
  have hT : A * T = B := by
    rw [show T = M.inv A * B from rfl, ← Matrix.mul_assoc, h.left.mul_inv, Matrix.one_mul]
  obtain ⟨G, u, hG⟩ := h.swap.schur.gram
  have hg : IsUnit (G () ()) := by
    refine ⟨⟨_, M.inv G () (), ?_, ?_⟩, rfl⟩
    · simpa [mul_apply] using congrArg (fun F : M.Sq Unit => F () ()) (M.mul_inv u)
    · simpa [mul_apply] using congrArg (fun F : M.Sq Unit => F () ()) (M.inv_mul u)
  obtain ⟨a, hp, hv, hne, e⟩ := make_node hi hs p v D G hg
  have hB : R * Dᴴ = B := by
    dsimp only [D]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, hR, hT]
  have hB' : D * Rᴴ = Bᴴ := by simpa using congrArg Matrix.conjTranspose hB
  have hC : D * Dᴴ + G * Gᴴ = C := by
    rw [← hG, schur, conjTranspose_conjTranspose]
    have eq : D * Dᴴ = Bᴴ * M.inv A * B := by
      rw [show Dᴴ = Rᴴ * T by simp [D], ← Matrix.mul_assoc, hB', Matrix.mul_assoc]
    rw [eq, add_sub_cancel]
  refine ⟨a, hp, hv, hne, e.trans ?_⟩
  change fromBlocks R 0 D G * (fromBlocks R 0 D G)ᴴ = _
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hR, hB, hB', hC, attach]

end Forest
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Existence of a pool
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

namespace Forest

variable {M}
variable {α : Type}
variable (Y : M.Sq κ) (p : κ → Bool) (w : κ → α)

private structure Matches (e : ι → κ) (l : ι → Address M α) : Prop where
  inj : Function.Injective l
  flag : ∀ i, (l i).perm = p (e i)
  val : ∀ i, (l i).value = w (e i)
  matrix : (gram M).submatrix l l = Y.submatrix e e

variable {Y p w} {e : ι → κ} {l : ι → Address M α}

private lemma Matches.finish (h : Matches Y p w e l) (he : Function.Bijective e) :
    ∃ k, Matches Y p w id k ∧ ∀ i, k (e i) = l i := by
  let r := Equiv.ofBijective e he
  have rv (j) : e (r.symm j) = j := r.apply_symm_apply _
  refine ⟨l ∘ r.symm, ⟨h.inj.comp r.symm.injective, ?_, ?_, ?_⟩, ?_⟩
  · intro j; rw [Function.comp_apply, h.flag, rv]; rfl
  · intro j; rw [Function.comp_apply, h.val, rv]; rfl
  · rw [← submatrix_submatrix, h.matrix, submatrix_submatrix,
      show e ∘ r.symm = id from funext rv]
  · exact fun i => congrArg l (r.symm_apply_apply i)

private lemma Matches.complete [Fintype ι] (hy : M.PD Y)
    (h : Matches Y p w e l) (he : Function.Injective e)
    (s : Finset κ) (hs : ∀ j ∉ s, j ∈ Set.range e) :
    ∃ k, Matches Y p w id k ∧ ∀ i, k (e i) = l i := by
  classical
  induction s using Finset.induction_on generalizing ι with
  | empty => exact h.finish ⟨he, fun j => hs j (by simp)⟩
  | @insert j s hj ih =>
    by_cases hj' : j ∈ Set.range e
    · apply ih h he
      intro i hi
      by_cases hij : i = j
      · exact hij ▸ hj'
      · exact hs i (by simp [hi, hij])
    let f : Unit → κ := fun _ => j
    let g := Sum.elim e f
    have hg : Function.Injective g := by
      rintro (i|i) (k|k) t
      · exact congrArg _ (he t)
      · exact False.elim (hj' ⟨_, t⟩)
      · exact False.elim (hj' ⟨_, t.symm⟩)
      · rfl
    have eq := M.submatrix_sumElim hy.hermitian e f
    have hpd := hy.submatrix hg
    rw [show g = Sum.elim e f from rfl, eq] at hpd
    obtain ⟨a, hp, hw, hne, ha⟩ := extend_one (p j) (w j) hpd h.matrix
    let l' := Sum.elim l (fun _ : Unit => a)
    have hm : Matches Y p w g l' := by
      refine ⟨?_, ?_, ?_, ha.trans eq.symm⟩
      · rintro (i|i) (k|k) t
        · exact congrArg _ (h.inj t)
        · exact False.elim (hne _ t)
        · exact False.elim (hne _ t.symm)
        · rfl
      · rintro (i|i)
        · exact h.flag i
        · exact hp
      · rintro (i|i)
        · exact h.val i
        · exact hw
    have hs' : ∀ k ∉ s, k ∈ Set.range g := by
      intro k hk
      by_cases hkj : k = j
      · exact ⟨Sum.inr (), hkj.symm⟩
      · obtain ⟨i, hi⟩ := hs k (by simp [hk, hkj])
        exact ⟨Sum.inl i, hi⟩
    obtain ⟨k, hk, hkl⟩ := ih hm hg hs'
    exact ⟨k, hk, fun i => hkl (Sum.inl i)⟩

variable (M)
def covariance : M.Sq (Address M α) :=
  gram M + M.floor Address.perm

variable {M}

private lemma cov_sub (hinj : Function.Injective l) :
    (covariance M).submatrix l l =
      (gram M).submatrix l l + M.floor (Address.perm ∘ l) := by
  rw [← M.floor_submatrix Address.perm hinj]; rfl

variable (M)

def pool : M.Pool α where
  Addr := Address M α
  perm := Address.perm
  v := Address.value
  X := covariance M
  above l := by
    rw [Above, cov_sub l.injective, add_sub_cancel_right]
    exact pd_gram l.injective
  extend e l p w Y h hp hw hy := by
    have hm : Matches (Y - M.floor p) p w e l := by
      refine ⟨l.injective, fun i => (hp i).symm, fun i => (hw i).symm, ?_⟩
      rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, hy, cov_sub l.injective,
        M.floor_submatrix p e.injective, show p ∘ e = Address.perm ∘ l from funext hp,
        add_sub_cancel_right]
    obtain ⟨k, hk, he⟩ := hm.complete h.diff e.injective Finset.univ (by simp)
    refine ⟨⟨k, hk.inj⟩, he, hk.flag, hk.val, ?_⟩
    change (covariance M).submatrix k k = Y
    rw [cov_sub hk.inj, hk.matrix, show Address.perm ∘ k = p from funext hk.flag,
      submatrix_id_id, sub_add_cancel]

end Forest

theorem pool_nonempty (α : Type) : Nonempty (M.Pool α) := ⟨Forest.pool M⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

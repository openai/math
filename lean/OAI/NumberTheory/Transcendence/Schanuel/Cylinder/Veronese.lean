module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder
open Finset

/-- Cube of subsets (axes indexed 0 to d−1). -/
abbrev Tips (d : ℕ) := Finset (Fin d)

variable {d : ℕ}

section web
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Product of edge shifts. Web entry at row s column t allows transfer
from t to s if s obtained by removing axes from t. -/
def web (u : Fin d → R) : Matrix (Tips d) (Tips d) R :=
  .of fun s t => if s ⊆ t then ∏ j ∈ t \ s, u j else 0

theorem web_apply (u : Fin d → R) (s t) :
    web u s t = if s ⊆ t then ∏ j ∈ t \ s, u j else 0 := rfl

@[simp] theorem web_self (u : Fin d → R) (s) : web u s s = 1 := by simp [web_apply]

@[simp] theorem web_zero : web (0 : Fin d → R) = 1 := by
  ext s t
  rw [Matrix.one_apply]
  split
  · rename_i h
    rw [h, web_self]
  rw [web_apply]
  split
  · obtain ⟨j, hj⟩ : (t \ s).Nonempty := by
      rw [sdiff_nonempty]
      exact fun bad => ‹s ≠ t› (Subset.antisymm ‹_› bad)
    exact prod_eq_zero hj rfl
  · rfl

theorem web_add (u v : Fin d → R) : web (u + v) = web u * web v := by
  ext s t
  symm
  calc
    _ = ∑ w ∈ Icc s t, (∏ j ∈ w \ s, u j) * (∏ j ∈ t \ w, v j) := by
      have eq : Icc s t = univ.filter (· ∈ Icc s t) := by ext; simp
      rw [Matrix.mul_apply, eq, sum_filter]
      refine sum_congr rfl fun w _ => ?_
      rw [web_apply u, ite_mul]
      simp [mem_Icc, web_apply, mul_ite, ite_and]
    _ = _ := by
      rw [web_apply]
      split
      next h =>
        have c : ∀ w ∈ (t \ s).powerset, (s ∪ w) \ s = w := by
          intro w hw
          have d : Disjoint s w := disjoint_sdiff.mono_right (mem_powerset.mp hw)
          exact d.sup_sdiff_cancel_left
        rw [Icc_eq_image_powerset h, sum_image]
        · simp only [Pi.add_apply, prod_add]
          refine sum_congr rfl fun w hw => ?_
          rw [c w hw, sdiff_sdiff]
          rfl
        · intro a ha b hb e
          dsimp at e
          rw [← c a ha, e, c b hb]
      next h =>
        rw [Icc_eq_empty h, sum_empty]

theorem web_map (f : R →+* S) (u : Fin d → R) :
    web (f ∘ u) = (web u).map f := by
  ext
  simp [web_apply, apply_ite f, map_prod]

/-- Off-diagonal entries of one edge shift. -/
theorem web_single_ne (j : Fin d) (u : R) (s t : Tips d) (hne : s ≠ t) :
    web (Pi.single j u) s t = if t = insert j s then u else 0 := by
  rw [web_apply]
  split
  next sub =>
    split
    next h =>
      have hj : j ∉ s := fun hj => hne (by rw [h, insert_eq_of_mem hj])
      simp [h, insert_sdiff_of_notMem _ hj]
    next h =>
      have : ∃ i ∈ t \ s, i ≠ j := by
        by_contra! bad
        have e : t \ s = {j} :=
          eq_singleton_iff_unique_mem.mpr ⟨by
            obtain ⟨i, hi⟩ : (t \ s).Nonempty := sdiff_nonempty.mpr fun sub' =>
              hne (sub.antisymm sub')
            rwa [bad i hi] at hi, bad⟩
        exact h (by rw [← singleton_union, ← e, sdiff_union_of_subset sub])
      obtain ⟨i, hi, hij⟩ := this
      exact prod_eq_zero hi (Pi.single_eq_of_ne hij _)
  next sub =>
    exact (ite_eq_right fun h => sub (by rw [h]; exact subset_insert ..)).symm

end web

/-! ## Quotient -/

/-- Grade from the all-axes subset down. -/
def rank (s : Tips d) : Fin (d + 1) :=
  ⟨d - s.card, by omega⟩

theorem card_le (s : Tips d) : s.card ≤ d := by simpa using s.card_le_univ

theorem rank_val (s : Tips d) : (rank s).val = d - s.card := rfl

theorem rank_eq (s : Tips d) (i : Fin (d + 1)) :
    rank s = i ↔ s.card = d - i.val := by
  rw [Fin.ext_iff, rank_val]; have := card_le s; omega

theorem rank_surj (i : Fin (d + 1)) : ∃ s : Tips d, rank s = i := by
  have : d - i.val ≤ (univ (α := Fin d)).card := by simp
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq this
  exact ⟨s, (rank_eq _ _).mpr hs⟩

section
variable {R : Type*} [Field R] [CharZero R]

/-- Weighted row sum on each level. -/
def stem (d : ℕ) (R : Type*) [Field R] : Matrix (Fin (d + 1)) (Tips d) R :=
  .of fun i s => if rank s = i then (s.card.factorial : R) else 0

omit [CharZero R] in
theorem stem_apply (i : Fin (d + 1)) (s) :
    stem d R i s = if rank s = i then (s.card.factorial : R) else 0 := rfl

omit [CharZero R] in
private theorem stem_web_apply (u : R) (i : Fin (d + 1)) (t) :
    (stem d R * web (fun _ : Fin d => u)) i t =
      ↑(t.card.choose (d - i.val)) *
        (↑((d - i.val).factorial) * u ^ (t.card - (d - i.val))) := by
  let k := d - i.val
  rw [Matrix.mul_apply, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  have eq : t.powersetCard k = univ.filter (fun s => rank s = i ∧ s ⊆ t) := by
    ext; simp [rank_eq, k, and_comm]
  rw [eq, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [stem_apply, web_apply]
  by_cases h : rank s = i
  · by_cases h' : s ⊆ t
    · simp [h, h', card_sdiff_of_subset, (rank_eq _ _).mp h]
    · simp [h']
  · simp [h]

/-- At equal parameters on all axes, the web descends to the Veronese shift
with the displayed entries. -/
theorem stem_web (u : R) (V : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (hV : ∀ i j, V i j = if j ≤ i then
      u ^ (i.val - j.val) / ((i.val - j.val).factorial : R) else 0) :
    stem d R * web (fun _ : Fin d => u) = V * stem d R := by
  ext i t
  rw [stem_web_apply, Matrix.mul_apply]
  simp only [stem_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [hV]
  have := card_le t
  have := rank_val t
  split
  next h =>
    have hs : d - i.val ≤ t.card := by omega
    rw [show i.val - (rank t).val = t.card - (d - i.val) by omega,
      ← Nat.choose_mul_factorial_mul_factorial hs, Nat.cast_mul, Nat.cast_mul]
    rw [div_mul_eq_mul_div, mul_assoc]
    have nz : ((t.card - (d - i.val)).factorial : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff nz]
    ac_rfl
  next h =>
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- A graded section; not claiming it also intertwines the shifts. -/
theorem stem_split (d : ℕ) (R : Type*) [Field R] [CharZero R] :
    ∃ P : Matrix (Tips d) (Fin (d + 1)) R,
       stem d R * P = 1 ∧ ∀ s i, rank s ≠ i → P s i = 0 := by
  choose b hb using (rank_surj (d := d))
  refine ⟨.of fun s i => if b i = s then (s.card.factorial : R)⁻¹ else 0, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [stem_apply, hb]
    simp only [eq_comm (a := j) (b := i)]
    have nz : ((b j).card.factorial : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    split
    · exact mul_inv_cancel₀ nz
    · rw [zero_mul]
  · intro s i h
    exact ite_eq_right fun e => h (by rw [← e, hb])
end

/-! ## Along one direction, decomposition into edges -/

/-- Edges indexed by their cold endpoints, missing axis j. -/
abbrev Edge (j : Fin d) := {s : Tips d // j ∉ s}

def tip (j : Fin d) (e : Edge j) : Unit ⊕ Unit → Tips d
  | .inl _ => e
  | .inr _ => insert j e.val

theorem tip_inl (j : Fin d) (e : Edge j) : tip j e (.inl ()) = e.val := rfl

theorem tip_inr (j : Fin d) (e : Edge j) : tip j e (.inr ()) = insert j e.val := rfl

theorem tip_erase (j : Fin d) (e : Edge j) (i) : (tip j e i).erase j = e.val := by
  cases i
  · exact erase_eq_of_notMem e.property
  · exact erase_insert e.property

/-- Edge decomposition. -/
def edges (j : Fin d) : (Σ _ : Edge j, Unit ⊕ Unit) ≃ Tips d where
  toFun x := tip j x.1 x.2
  invFun s := ⟨⟨s.erase j, notMem_erase _ _⟩, if j ∈ s then .inr () else .inl ()⟩
  left_inv := by
    rintro ⟨e, i⟩
    cases i <;> simp [tip, e.property]
  right_inv s := by
    dsimp
    split
    · exact insert_erase ‹_›
    · exact erase_eq_of_notMem ‹_›

theorem edges_mk (j : Fin d) (e : Edge j) (i) : edges j ⟨e, i⟩ = tip j e i := rfl

theorem rank_adjacent (j : Fin d) (e : Edge j) :
    (rank (tip j e (.inl ()))).val = (rank (tip j e (.inr ()))).val + 1 := by
  rw [tip_inl, tip_inr, rank_val, rank_val]
  have := card_le (d := d) (insert j e.val)
  have := card_insert_of_notMem e.property
  omega

variable {R : Type*}

section
variable [CommSemiring R]

theorem web_edge_off_diag (j : Fin d) (u : R) {e e' : Edge j} (h : e ≠ e') (i i') :
    web (Pi.single j u) (tip j e i) (tip j e' i') = 0 := by
  rw [web_single_ne]
  · apply ite_eq_right
    intro he
    apply h
    apply Subtype.ext
    rw [← tip_erase j e i, ← tip_erase j e' i', he]
    simp
  · intro he
    apply h
    apply Subtype.ext
    rw [← tip_erase j e i, ← tip_erase j e' i', he]

theorem web_edge_rise (j : Fin d) (e : Edge j) (u : R) :
    web (Pi.single j u) (tip j e (.inl ())) (tip j e (.inr ())) = u := by
  rw [tip_inl, tip_inr, web_single_ne, ite_eq_left rfl]
  exact (insert_ne_self.mpr e.property).symm

theorem web_edge_other (j : Fin d) (e : Edge j) (u : R) :
    web (Pi.single j u) (tip j e (.inr ())) (tip j e (.inl ())) = 0 := by
  rw [tip_inl, tip_inr, web_apply]
  exact ite_eq_right fun h => e.property (h (mem_insert_self ..))

/-- Changing scale on each grade. -/
theorem web_scale (u : Fin d → R) (b : R) (s t : Tips d) :
    web (fun j => u j * b) s t * b ^ (rank t).val =
      web u s t * b ^ (rank s).val := by
  rw [web_apply, web_apply]
  split
  next sub =>
    rw [prod_mul_distrib, prod_const, mul_assoc, ← pow_add]
    have e : (t \ s).card + (rank t).val = (rank s).val := by
      rw [card_sdiff_of_subset sub, rank_val, rank_val]
      have := card_le t
      have := card_le_card sub
      omega
    rw [e]
  next => rw [zero_mul, zero_mul]

end

/-! ## GL version -/

section
variable [CommRing R]

def webGL : Multiplicative (Fin d → R) →* (Matrix (Tips d) (Tips d) R)ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun u => web u.toAdd
    map_one' := web_zero
    map_mul' := fun _ _ => web_add _ _
  }

theorem webGL_val (u : Fin d → R) : (webGL (.ofAdd u)).val = web u := rfl

theorem webGL_axis_zpow (j : Fin d) (n : ℤ) :
    webGL (.ofAdd (Pi.single j (n : R))) =
      webGL (.ofAdd (Pi.single j (1 : R))) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, ← Pi.single_smul, zsmul_one]
end

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

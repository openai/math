module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
public import OAI.LinearAlgebra.GeneralLinear.Bruhat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-! ## Upper block and block diagonal group -/

variable {α : Type} [LinearOrder α]

def par (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) where
  carrier := {g | g.val.BlockTriangular w}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' := by
    intro g h
    change BlockTriangular g⁻¹.val w
    simpa using blockTriangular_inv_of_blockTriangular (M := g.val) h

def levi (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) :=
  par R w ⊓ par R (OrderDual.toDual ∘ w)

section

variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}

lemma mem_par : g ∈ par R w ↔ ∀ ⦃i j⦄, w j < w i → g i j = 0 := Iff.rfl

lemma mem_levi : g ∈ levi R w ↔ ∀ ⦃i j⦄, w i ≠ w j → g i j = 0 :=
  ⟨fun ⟨h, k⟩ _ _ hij => hij.lt_or_gt.elim (fun h' => mem_par.mp k h') (fun h' => mem_par.mp h h'),
    fun h => ⟨mem_par.mpr fun _ _ h' => h h'.ne', mem_par.mpr fun _ _ h' => h h'.ne'⟩⟩

lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)

lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h

lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩

lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')

end

/-! ## Lifting invertible matrices -/

lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩

variable {K : Type} [Field K]

def glInt (n : ℕ) (O : ValuationSubring K) : Subgroup (Gn n K) :=
  (Gn.map O.subtype).range

lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g

lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩

open Elimination

private lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by simp [one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩

private lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))

lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩

private lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _

private lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩

/-! ## Bases torsor -/

section

variable {E : Type} [AddCommGroup E] [Module K E]

def changeMatrix (e b : Basis (Fin n) K E) : Gn n K :=
  ⟨e.toMatrix b, b.toMatrix e,
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩

lemma changeMatrix_apply (e b : Basis (Fin n) K E) (i j) :
    changeMatrix e b i j = e.repr (b j) i := rfl

lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)

lemma changeMatrix_inv (a b : Basis (Fin n) K E) :
    (changeMatrix a b)⁻¹ = changeMatrix b a := rfl

lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl

lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩

end

/-! ## Normalizing a flag representative -/

lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]

/-! ## Character on a Levi subgroup -/

section

variable {R S : Type} [CommRing R] [CommRing S]

/-- The block of `A` at weight `k`. -/
def atWeight (w : Fin n → ℕ) (A : Mat n n R) (k : ℕ) :
    Matrix {i // w i = k} {i // w i = k} R :=
  A.submatrix Subtype.val Subtype.val

lemma atWeight_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) (k : ℕ) :
    atWeight w (g.val * B) k = atWeight w g.val k * atWeight w B k := by
  ext i j
  rw [atWeight, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have h : w i ≠ w l := fun he => hl ⟨⟨l, he.symm.trans i.2⟩, rfl⟩
    rw [mem_levi.mp hg h, zero_mul]
  · intro
    rfl

/-- Block-determinant character, multiplicative on the Levi of weight `w`. -/
def charOne (w : Fin n → ℕ) (A : Mat n n R) : R :=
  ∏ k ∈ Finset.univ.image w, (atWeight w A k).det ^ k

lemma charOne_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) :
    charOne w (g.val * B) = charOne w g.val * charOne w B := by
  simp only [charOne, atWeight_mul hg, det_mul, mul_pow, Finset.prod_mul_distrib]

lemma charOne_of_upper (w : Fin n → ℕ) {A : Mat n n R}
    (h : A.BlockTriangular id) :
    charOne w A = ∏ i, (A i i) ^ w i := by
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to
    (g := w) (t := Finset.univ.image w) (fun i hi => Finset.mem_image_of_mem w hi) _)
  unfold charOne
  refine Finset.prod_congr rfl fun k _ => ?_
  have h' : (atWeight w A k).BlockTriangular id := fun _ _ hij => h hij
  rw [det_of_isUpperTriangular h', ← Finset.prod_pow,
    Finset.prod_subtype _ (p := fun i => w i = k) (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun e : ℕ => (A i i) ^ e) i.2.symm

lemma charOne_one (w : Fin n → ℕ) : charOne w (1 : Mat n n R) = 1 := by
  simp [charOne_of_upper w blockTriangular_one]

lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]

lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))

lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory

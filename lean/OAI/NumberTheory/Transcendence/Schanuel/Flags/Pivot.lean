module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

/-!
# Filtered pivoting over a valuation ring

Induce a frame along an injection or a surjection. The frame is defined over
the ring. A compatible splitting up to a nonzero scalar gives generic strictness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix Specialization

variable {R m n : Type*}
variable [CommRing R] [Fintype m] [Fintype n]
variable [DecidableEq n]

namespace Pivot

/-! The raw version takes an injective matrix into an m-space
graded by `d`, and orders those degrees via an arbitrary `key`
(so we can reverse it for the dual argument). We multiply on
the right by an invertible matrix, assigning a degree to each
resultant column. Pivot at a row of MINIMAL key, choosing an
entry that divides the whole (remaining) row.
-/

structure Done (d : m → ℕ) (key : ℕ → ℤ) (s : Finset n)
    (B : Matrix m n R) (e : n → ℕ) (L : Matrix n m R) (c : R) : Prop where
  ne : c ≠ 0
  forward : ∀ {i j}, j ∈ s → key (d i) < key (e j) → B i j = 0
  backward : ∀ {j i}, key (e j) < key (d i) → L j i = 0
  pending : ∀ {j i}, j ∉ s → L j i = 0
  split : L * B = diagonal (fun j => if j ∈ s then c else 0)

omit [Fintype m] in
/-- Clear a pivot row. -/
lemma clear
    (B : Matrix m n R) (s : Finset n) (p : m) (j : n) (hj : j ∉ s)
    (hd : ∀ k ∉ s, B p j ∣ B p k) :
    ∃ U : GL n R,
      (∀ k ∈ s, ∀ i, (B * U.val) i k = B i k) ∧
      (∀ i, (B * U.val) i j = B i j) ∧
      (∀ k ∉ s, k ≠ j → (B * U.val) p k = 0) ∧
      (∀ i ∈ s, ∀ k, U.val i k = if i = k then 1 else 0) := by
  have aux (k : n) :
      ∃ a, (k ∈ s → a = 0) ∧ (k = j → a = 0) ∧
        (k ∉ s → k ≠ j → B p k = B p j * a) := by
    by_cases hk : k ∈ s
    · exact ⟨0, fun _ => rfl, fun _ => rfl, fun h => (h hk).elim⟩
    by_cases h : k = j
    · exact ⟨0, fun _ => rfl, fun _ => rfl, fun _ g => (g h).elim⟩
    obtain ⟨a, ha⟩ := hd k hk
    exact ⟨a, fun g => (hk g).elim, fun g => (h g).elim, fun _ _ => ha⟩
  choose a zero zero' mul using aux
  let T : Matrix n n R := of fun i k => if i = j then a k else 0
  have sq : T * T = 0 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : l = j
    · simp [T, zero' l h]
    · simp [T, h]
  let U : GL n R := ⟨1 - T, 1 + T,
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
         Matrix.mul_one, sq, add_zero, add_sub_cancel_right],
    by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul,
         Matrix.one_mul, sq, add_zero, add_sub_cancel_right]⟩
  have act (i : m) (k : n) :
      (B * U.val) i k = B i k - B i j * a k := by
    rw [show U.val = 1 - T from rfl, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_apply, Matrix.mul_apply]
    simp [T]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    rw [act, zero k hk, mul_zero, sub_zero]
  · intro i
    rw [act, zero' j rfl, mul_zero, sub_zero]
  · intro k hk hj
    rw [act, ← mul k hk hj, sub_self]
  · intro i hi k
    have h : i ≠ j := by rintro rfl; contradiction
    rw [show U.val = 1 - T from rfl]
    simp [T, h, Matrix.one_apply]

variable {s : Finset n} {B : Matrix m n R}

lemma pick [Nontrivial R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (d : m → ℕ) (key : ℕ → ℤ) (hs : ∃ j, j ∉ s)
    (mono : ∃ Q : Matrix n m R, Q * B = (1 : Matrix n n R)) :
    ∃ j ∉ s, ∃ p, B p j ≠ 0 ∧
      (∀ i, key (d i) < key (d p) → B i j = 0) ∧
      (∀ k ∉ s, B p j ∣ B p k) := by
  classical
  let X := Finset.univ.filter fun i => ∃ j ∉ s, B i j ≠ 0
  have hx : X.Nonempty := by
    obtain ⟨j, hj⟩ := hs
    obtain ⟨Q, hQ⟩ := mono
    obtain ⟨i, hi⟩ : ∃ i, B i j ≠ 0 := by
      by_contra! h
      have r : (Q * B) j j = 0 := by simp [Matrix.mul_apply, h]
      rw [hQ, one_apply_eq] at r
      exact one_ne_zero r
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hi⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image X (fun i => key (d i)) hx
  obtain ⟨_, j₀, hj₀, nz⟩ := Finset.mem_filter.mp hp
  let : LE R := ⟨(· ∣ ·)⟩
  let : IsTrans R (fun a b => b ≤ a) := ⟨fun _ _ _ h k => dvd_trans k h⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_minimalFor (fun j => B p j) sᶜ
    ⟨j₀, Finset.mem_compl.mpr hj₀⟩
  have hj' := Finset.mem_compl.mp hj
  have div (k : n) (hk : k ∉ s) : B p j ∣ B p k :=
    (total ..).elim id (hjmin (Finset.mem_compl.mpr hk))
  refine ⟨j, hj', p, ne_zero_of_dvd_ne_zero nz (div _ hj₀), ?_, div⟩
  intro i hi
  by_contra h
  exact not_le_of_gt hi (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj', h⟩))

variable {d : m → ℕ} {key : ℕ → ℤ} {e : n → ℕ} {L : Matrix n m R} {c : R}

/-- After clearing, read off a new coordinate for the generic
splitting. Project away the previously processed columns then
read at the pivot row. -/
lemma addPivot [IsDomain R]
    (ok : Done d key s B e L c)
    (j : n) (hj : j ∉ s) (p : m)
    (pivot : B p j ≠ 0)
    (low : ∀ i, key (d i) < key (d p) → B i j = 0)
    (cleared : ∀ k ∉ s, k ≠ j → B p k = 0) :
    ∃ e' L' c', Done d key (insert j s) B e' L' c' := by
  classical
  let P : Matrix m m R := c • (1 : Matrix m m R) - B * L
  refine ⟨Function.update e j (d p), (B p j • L).updateRow j (P p),
    B p j * c, mul_ne_zero pivot ok.ne, ?_, ?_, ?_, ?_⟩
  · intro i k hk h
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at h
      exact low i h
    rw [Function.update_of_ne hkj] at h
    exact ok.forward ((Finset.mem_insert.mp hk).resolve_left hkj) h
  · intro k i h
    by_cases hk : k = j
    · subst k
      rw [updateRow_self]
      rw [Function.update_self] at h
      have hpi : p ≠ i := by rintro rfl; exact lt_irrefl _ h
      have hp : (B * L) p i = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k ∈ s
        · rcases lt_or_ge (key (d p)) (key (e k)) with h' | h'
          · rw [ok.forward hk h', zero_mul]
          · rw [ok.backward (lt_of_le_of_lt h' h), mul_zero]
        rw [ok.pending hk, mul_zero]
      simp [P, hpi, hp]
    rw [Function.update_of_ne hk] at h
    rw [updateRow_ne hk, Matrix.smul_apply, ok.backward h, smul_zero]
  · intro k i hk
    obtain ⟨hkj, hk'⟩ := not_or.mp (mt Finset.mem_insert.mpr hk)
    rw [updateRow_ne hkj, Matrix.smul_apply, ok.pending hk', smul_zero]
  · rw [updateRow_mul, Matrix.smul_mul, ok.split]
    ext k l
    by_cases hk : k = j
    · subst k
      rw [updateRow_self]
      change (P * B) p l = _
      dsimp only [P]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        ok.split, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal,
        smul_eq_mul, diagonal_apply]
      by_cases hl : j = l
      · subst l
        simp [hj, mul_comm]
      rw [ite_eq_right hl]
      by_cases hls : l ∈ s
      · rw [ite_eq_left hls, mul_comm, sub_self]
      rw [cleared l hls (Ne.symm hl), mul_zero, zero_mul, sub_self]
    rw [updateRow_ne hk, Matrix.smul_apply, diagonal_apply, diagonal_apply]
    simp [hk]

variable [IsDomain R]

lemma step (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (ok : Done d key s B e L c)
    (mono : ∃ Q : Matrix n m R, Q * B = 1) (hs : ∃ j, j ∉ s) :
    ∃ j ∉ s, ∃ U : GL n R, ∃ e' L' c',
      Done d key (insert j s) (B * U.val) e' L' c' := by
  obtain ⟨j, hj, p, pivot, low, divides⟩ := pick total d key hs mono
  obtain ⟨U, h1, h2, cleared, fix⟩ := clear B s p j hj divides
  have ok' : Done d key s (B * U.val) e L c := by
    refine ⟨ok.ne, ?_, @ok.backward, @ok.pending, ?_⟩
    · intro i k hk h
      rw [h1 k hk, ok.forward hk h]
    · rw [← Matrix.mul_assoc, ok.split]
      ext i k
      rw [diagonal_mul, diagonal_apply]
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi, fix i hi]
        simp
      simp [hi]
  exact ⟨j, hj, U, addPivot ok' j hj p (by rwa [h2])
    (fun i h => by rw [h2, low i h]) cleared⟩

lemma mono (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (d : m → ℕ) (key : ℕ → ℤ)
    (mono : ∃ Q : Matrix n m R, Q * B = 1) :
    ∃ (U : GL n R) (e : n → ℕ),
      ShiftGE (key ∘ d) (key ∘ e) 0 (B * U.val) ∧
        ∃ c : R, c ≠ 0 ∧ ∃ L : Matrix n m R,
          ShiftGE (key ∘ e) (key ∘ d) 0 L ∧
          L * (B * U.val) = c • (1 : Matrix n n R) := by
  classical
  let P (s : Finset n) : Prop := ∃ U : GL n R, ∃ e L c,
    Done d key s (B * U.val) e L c
  have init : P ∅ := by
    refine ⟨1, 0, 0, 1, one_ne_zero, ?_, ?_, ?_, ?_⟩
    · simp
    · intro j i h; rfl
    · intro j i h; rfl
    · simp
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init⟩⟩
  obtain ⟨_, U, e, L, c, ok⟩ := Finset.mem_filter.mp hs
  have all (j : n) : j ∈ s := by
    by_contra hj
    obtain ⟨Q, hQ⟩ := mono
    have hQ' : ((U⁻¹).val * Q) * (B * U.val) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, Units.inv_mul]
    obtain ⟨k, hk, V, e', L', c', ok'⟩ := step total ok ⟨_, hQ'⟩ ⟨j, hj⟩
    rw [Matrix.mul_assoc] at ok'
    have hp : P (insert k s) := ⟨U * V, e', L', c', ok'⟩
    have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    rw [Finset.card_insert_of_notMem hk] at this
    exact Nat.not_succ_le_self _ this
  refine ⟨U, e, ?_, c, ok.ne, L, ?_, ?_⟩
  · intro i j h
    exact ok.forward (all j) (sub_neg.mp h)
  · intro i j h
    exact ok.backward (sub_neg.mp h)
  rw [ok.split]
  ext i j
  simp [diagonal_apply, all, Matrix.one_apply]

end Pivot

@[expose] public section

variable [DecidableEq m]
variable {F : Frame n R} {G : Frame m R} {M : Matrix m n R}

/-- Generic strictness. `true` for mono and `false` for epi. -/
def Strict (mono : Bool) (F : Frame n R) (G : Frame m R) (M : Matrix m n R) : Prop :=
  F.Arrow G M ∧ ∃ c : R, c ≠ 0 ∧ ∃ P, G.Arrow F P ∧
    if mono then P * M = c • (1 : Matrix n n R)
    else M * P = c • (1 : Matrix m m R)

lemma exists_strict_mono [IsDomain R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (mono : ∃ Q : Matrix n m R, Q * M = 1) (G : Frame m R) :
    ∃ F, Strict true F G M := by
  obtain ⟨Q, hQ⟩ := mono
  have mono' : Q * G.mat * (G.coor * M) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.mat, G.mat_mul_coor, Matrix.one_mul, hQ]
  obtain ⟨U, e, hm, c, hc, L, hL, split⟩ :=
    Pivot.mono total G.degree (fun i => -(i : ℤ)) ⟨_, mono'⟩
  let F : Frame n R := ⟨e, U⟩
  refine ⟨F, hm, c, hc, F.mat * L * G.coor, ?_, ?_⟩
  · rw [Frame.Arrow, Frame.twist_untwist]
    exact hL
  · rw [ite_eq_left rfl]
    change L * F.Twist G M = _ at split
    rw [← Frame.untwist F F (_ * M), F.twist_mul G, Frame.twist_untwist,
      split, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, F.mat_mul_coor]

lemma exists_strict_epi [IsDomain R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (epi : ∃ Q : Matrix n m R, M * Q = 1) (F : Frame n R) :
    ∃ G, Strict false F G M := by
  obtain ⟨Q, hQ⟩ := epi
  have mono : (F.coor * Q)ᵀ * (M * F.mat)ᵀ = 1 := by
    rw [← transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.mat,
      F.mat_mul_coor, Matrix.one_mul, hQ, transpose_one]
  obtain ⟨U, e, hm, c, hc, L, hL, split⟩ :=
    Pivot.mono total F.degree (fun i => (i : ℤ)) ⟨_, mono⟩
  let G : Frame m R := ⟨e, ⟨(U⁻¹).valᵀ, U.valᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩⟩
  have twist : (F.Twist G M)ᵀ = (M * F.mat)ᵀ * U.val := by
    rw [Frame.Twist, show G.coor = U.valᵀ from rfl, Matrix.mul_assoc,
      transpose_mul, transpose_transpose]
  rw [← twist] at hm split
  have split' := congrArg Matrix.transpose split
  rw [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at split'
  refine ⟨G, ?_, c, hc, F.mat * Lᵀ * G.coor, ?_, ?_⟩
  · intro i j h
    exact hm (i := j) (j := i) (sub_neg.mpr (neg_lt_neg_iff.mp (sub_neg.mp h)))
  · rw [Frame.Arrow, Frame.twist_untwist]
    intro i j h
    exact hL (i := j) (j := i) (sub_neg.mpr (neg_lt_neg_iff.mp (sub_neg.mp h)))
  · rw [ite_eq_right (by decide)]
    rw [← Frame.untwist G G (M * _), G.twist_mul F, Frame.twist_untwist,
      split', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, G.mat_mul_coor]

variable {S : Type*} [CommRing S] {mono : Bool}

lemma twist_smul (c : R) :
    F.Twist G (c • M) = c • F.Twist G M := by
  rw [Frame.Twist, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma arrow_smul (h : F.Arrow G M) (c : R) : F.Arrow G (c • M) := by
  rw [Frame.Arrow, twist_smul]
  exact h.smul c

lemma arrow_map (h : F.Arrow G M) (φ : R →+* S) :
    (F.map φ).Arrow (G.map φ) (M.map φ) := by
  rw [Frame.Arrow, ← Frame.map_twist]
  exact h.map' φ (map_zero φ)

lemma Strict.map (h : Strict mono F G M) (φ : R →+* S)
    (inj : Function.Injective φ) :
    Strict mono (F.map φ) (G.map φ) (M.map φ) := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  refine ⟨arrow_map h φ, φ c, by simpa using inj.ne hc, P.map φ, arrow_map hP φ, ?_⟩
  split_ifs at split ⊢ <;>
    rw [← Matrix.map_mul, split,
      Matrix.map_smulₛₗ φ φ c (map_mul φ c),
      Matrix.map_one φ (map_zero φ) (map_one φ)]

lemma exists_surj {M : Matrix m n ℂ}
    (epi : ∃ Q : Matrix n m ℂ, M * Q = 1)
    (F : Frame n ℂ) :
    ∃ G, F.Surj G M := by
  have total (x y : ℂ) : x ∣ y ∨ y ∣ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact .inl ((isUnit_iff_ne_zero.mpr hx).dvd)
  obtain ⟨G, h, c, hc, P, hP, split⟩ := exists_strict_epi total epi F
  refine ⟨G, h, c⁻¹ • P, arrow_smul hP _, ?_⟩
  rw [ite_eq_right (by decide)] at split
  rw [Matrix.mul_smul, split, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {d : ℕ} {v : n → R}

lemma arrow_mem (h : F.Arrow G M) (hv : F.Mem d v) :
    G.Mem d (M *ᵥ v) := by
  intro i hi
  rw [mulVec_mulVec,
    show G.coor * M = F.Twist G M * F.coor by
      rw [Frame.Twist, Matrix.mul_assoc _ F.mat, F.mat_mul_coor, Matrix.mul_one],
    ← mulVec_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  change F.Twist G M i j * (F.coor *ᵥ v) j = 0
  rcases lt_or_ge d (F.degree j) with h' | h'
  · rw [hv j h', mul_zero]
  rw [h (i := i) (j := j) (by dsimp only; omega), zero_mul]

lemma mem_unscale [IsDomain R] {c : R} (hc : c ≠ 0)
    (h : F.Mem d (c • v)) : F.Mem d v := by
  intro i hi
  have e := h i hi
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hc

lemma Strict.mem_mono [IsDomain R] (h : Strict true F G M)
    (hv : G.Mem d (M *ᵥ v)) :
    F.Mem d v := by
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  have h := arrow_mem hP hv
  rw [ite_eq_left rfl] at split
  rw [mulVec_mulVec, split, smul_mulVec, one_mulVec] at h
  exact mem_unscale hc h

lemma Strict.mem_epi (h : Strict false F G M)
    {w : m → R} (hw : G.Mem d w) :
    ∃ c : R, c ≠ 0 ∧ ∃ v, F.Mem d v ∧ M *ᵥ v = c • w := by
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  rw [ite_eq_right (by decide)] at split
  refine ⟨c, hc, _, arrow_mem hP hw, ?_⟩
  rw [mulVec_mulVec, split, smul_mulVec, one_mulVec]

lemma surj_mem (h : F.Surj G M)
    {w : m → R} (hw : G.Mem d w) :
    ∃ v, F.Mem d v ∧ M *ᵥ v = w := by
  obtain ⟨_, P, hP, split⟩ := h
  refine ⟨_, arrow_mem hP hw, ?_⟩
  rw [mulVec_mulVec, split, one_mulVec]

lemma mem_map (h : F.Mem d v) (φ : R →+* S) :
    (F.map φ).Mem d (φ ∘ v) := by
  intro i hi
  rw [Frame.coor_map, ← RingHom.map_mulVec, h i hi, map_zero]

lemma lift_mem (φ : R →+* S) (σ : S →+* R) (split : ∀ x, φ (σ x) = x)
    (w : n → S) (h : (F.map φ).Mem d w) :
    ∃ v, F.Mem d v ∧ φ ∘ v = w := by
  let x := σ ∘ ((F.map φ).coor *ᵥ w)
  refine ⟨F.mat *ᵥ x, ?_, ?_⟩
  · intro i hi
    rw [mulVec_mulVec, F.coor_mul_mat, one_mulVec]
    exact (congrArg σ (h i hi)).trans (map_zero σ)
  funext i
  have e : φ ∘ x = (F.map φ).coor *ᵥ w := funext fun i => split _
  rw [Function.comp_apply, RingHom.map_mulVec, e, ← Frame.mat_map,
    mulVec_mulVec, Frame.mat_mul_coor, one_mulVec]

/-- TravelEstimate a frame in new ambient coordinates (the coordinate system
presented by the second frame). -/
def inCoords (F A : Frame n R) : Frame n R where
  degree := F.degree
  basis := A.basis⁻¹ * F.basis

variable (A : Frame n R) (B : Frame m R)

lemma coords_mat : (inCoords F A).mat = A.coor * F.mat := rfl

lemma coords_coor : (inCoords F A).coor = F.coor * A.mat := rfl

lemma map_coords (φ : R →+* S) :
    (inCoords F A).map φ = inCoords (F.map φ) (A.map φ) := by
  refine Frame.ext rfl ?_
  apply Units.ext
  change ((inCoords F A).map φ).mat = (inCoords (F.map φ) (A.map φ)).mat
  rw [Frame.mat_map, coords_mat, coords_mat, Matrix.map_mul,
    Frame.mat_map, Frame.coor_map]

lemma coords_mem :
    (inCoords F A).Mem d v ↔ F.Mem d (A.mat *ᵥ v) := by
  simp only [Frame.Mem, coords_coor, mulVec_mulVec]
  rfl

lemma arrow_coords (h : F.Arrow G M) :
    (inCoords F A).Arrow (inCoords G B) (A.Twist B M) := by
  rw [Frame.Arrow, Frame.Twist, coords_mat, coords_coor,
    ← Matrix.mul_assoc, Matrix.mul_assoc G.coor, Matrix.mul_assoc G.coor,
    Frame.untwist]
  exact h

lemma Strict.coords (h : Strict mono F G M) :
    Strict mono (inCoords F A) (inCoords G B) (A.Twist B M) := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  refine ⟨arrow_coords A B h, c, hc, B.Twist A P, arrow_coords B A hP, ?_⟩
  split_ifs at split ⊢ <;> rw [← Frame.twist_mul, split, twist_smul, Frame.twist_one]

lemma surj_coords (h : F.Surj G M) :
    (inCoords F A).Surj (inCoords G B) (A.Twist B M) := by
  obtain ⟨h, P, hP, split⟩ := h
  refine ⟨arrow_coords A B h, B.Twist A P, arrow_coords B A hP, ?_⟩
  rw [← Frame.twist_mul, split, Frame.twist_one]

end

end OAI.NumberTheory.Transcendence.Schanuel.Flags

module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-!
# Reading a window

`latRun p` on an input presentation lattice in **mode** coordinates:
condition on zero in the past, then read the present window.
Telescoping volume bound (exact here, no finite errors).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix Presentation ShiftedLattice
open scoped Kronecker

variable {ι : Type} {P : ℕ} [NeZero P] (p : Fin P)
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (X : Frame ι)

/-- Tail embedding, with the passive register. -/
def blot : Mats ((belt P m).toFrame.prod X) ((aisle p m).toFrame.prod X) :=
  fun i => cut p (m i) ⊗ₖ 1

/-- Window projection. -/
def read : Mats ((rack m).toFrame.prod X) ((aisle p m).toFrame.prod X) :=
  fun i => see p (m i) ⊗ₖ 1

lemma blot_iso (i) : (blot p m X i)ᴴ * blot p m X i = 1 := by
  rw [blot, conjTranspose_kronecker, ← mul_kronecker_mul, cut_iso]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

omit [NeZero P] in
lemma read_epi (i) : read p m X i * (read p m X i)ᴴ = 1 := by
  rw [read, conjTranspose_kronecker, ← mul_kronecker_mul, see_epi]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

lemma blot_inj (i) : Inj (blot p m X i) := Inj.of_left (blot_iso ..)
omit [NeZero P] in
lemma read_surj (i) : Surj (read p m X i) := Surj.of_right (read_epi ..)

variable {m X} {W : Env ι} {d : Bulk ι}
    (x : Lat W d ((belt P m).toFrame.prod X))

def latTail : Lat W d ((aisle p m).toFrame.prod X) :=
  x.pull _ _ (blot_inj p m X)

def latRun : Lat W d ((rack m).toFrame.prod X) :=
  (latTail p x).push _ _ (read_surj p m X)

variable [Sound]

lemma latTail_vol_first (hp : p.val = 0) : vol (latTail p x) = vol x := by
  refine Lat.vol_pull_unitary _ _ _ (blot_inj p m X) ?_ (blot_iso p m X)
  intro i
  rw [blot, conjTranspose_kronecker, ← mul_kronecker_mul, first_iso _ _ hp]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

lemma latRun_vol_last (hp : p.val + 1 = P) : vol (latRun p x) = vol (latTail p x) := by
  refine Lat.vol_push_unitary _ _ _ (read_surj p m X) (read_epi p m X) ?_
  intro i
  rw [read, conjTranspose_kronecker, ← mul_kronecker_mul, last_iso _ _ hp]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

section Neighbor

variable {p} {q : Fin P}

lemma latTail_vol_step (h : q.val = p.val + 1) :
    vol (latRun p x) + vol (latTail q x) = vol (latTail p x) := by
  let Q : Mats ((aisle p m).toFrame.prod X) ((aisle q m).toFrame.prod X) :=
    fun i => (rd (nextSeat (m i) h))ᴴ ⊗ₖ 1
  have comp (i) : blot p m X i * Q i = blot q m X i := by
    dsimp only [Q]
    rw [blot, ← mul_kronecker_mul, neighbor_cut, Matrix.mul_one]
    rfl
  have inj (i) : Inj (Q i) := by
    intro a b e
    apply blot_inj q m X i
    rw [← comp, ← mulVec_mulVec, ← mulVec_mulVec, e]
  let s i := (Prod.map (Sum.elim (slot p (m i)) (nextSeat (m i) h)) (id : X i → X i)) ∘
    (Equiv.sumProdDistrib ..).symm
  have bij (i) : Function.Bijective (s i) :=
    ((neighbor_bijective _ h).prodMap Function.bijective_id).comp
      (Equiv.sumProdDistrib ..).symm.bijective
  have rows (i) : fromRows (read p m X i) (Q i)ᴴ = rd (s i) := by
    dsimp only [Q]
    rw [read, see, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
      rd_tensor, rd_tensor]
    ext (a|b) j <;> rfl
  rw [show latTail q x = (latTail p x).pull _ Q inj from ?_]
  · refine Lat.vol_split_unitary _ _ _ _ _ (read_surj p m X) inj ?_ ?_
    · intro i
      rw [rows]
      exact rd_epi _ (bij i).injective
    · intro i
      rw [rows]
      exact rd_iso _ (bij i)
  · rw [latTail, latTail, Lat.pull_pull]
    exact Lat.pull_congr _ (.of_forall fun i => (comp i).symm)

end Neighbor

/-- Window volumes sum to the input volume, when computed at common scale. -/
lemma latRun_vol : ∑ q : Fin P, vol (latRun q x) = vol x := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let f := fun q : Fin (n+1) => vol (latTail q x)
    have e := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
    have h (i : Fin n) : vol (latRun i.castSucc x) = f i.castSucc - f i.succ :=
      eq_sub_of_add_eq (latTail_vol_step _ (q := i.succ) rfl)
    rw [Fin.sum_univ_castSucc, latRun_vol_last _ _ rfl, ← latTail_vol_first 0 x rfl]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, e, add_sub_cancel_right]

lemma latRun_natural {Y : Frame ι} (q : Fin P)
    (y : Lat W d ((belt P m).toFrame.prod Y))
    {M} (h : x.Arrow y M)
    {N : Mats ((rack m).toFrame.prod Y) ((rack m).toFrame.prod X)}
    (e : ∀ i, ∃ D : Matrix (aisle q m i × Y i) (aisle p m i × X i) ℂ,
      blot q m Y i * D = M i * blot p m X i ∧
      read q m Y i * D = N i * read p m X i) :
    (latRun p x).Arrow (latRun q y) N := by
  choose D hd he using e
  have t : (latTail p x).Arrow (latTail q y) D := by
    apply Lat.arrow_pull.mpr
    simp_rw [hd]
    exact h.comp (x.pull_arrow ..)
  apply Lat.push_arrow.mpr
  simp_rw [← he]
  exact ((latTail q y).arrow_push ..).comp t

lemma latRun_diagonal_arrow {y : Lat W d ((belt P m).toFrame.prod X)}
    {s : ∀ i, ((belt P m) i × X i) → ℂ}
    (h : x.Arrow y (fun i => diagonal (s i))) :
    (latRun p x).Arrow (latRun p y)
      (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id)) := by
  apply latRun_natural p x p y h
  intro i
  refine ⟨diagonal (s i ∘ Prod.map (seat p (m i)) id), ?_, ?_⟩
  · rw [blot, cut, ← conjTranspose_one, ← conjTranspose_kronecker, rd_tensor,
      diagonal_rd_adj]
  · rw [read, see, rd_tensor, rd_diagonal]
    rfl

omit [Sound] in
lemma inverse_diagonal {A : Type} [Fintype A] [DecidableEq A] {s : A → ℂ}
    (h : ∀ a, s a ≠ 0) :
    diagonal s * diagonal (fun a => (s a)⁻¹) = 1 ∧
    diagonal (fun a => (s a)⁻¹) * diagonal s = 1 := by
  simp [diagonal_mul_diagonal, h]

omit [Sound] in
lemma surj_diagonal {A : Type} [Fintype A] [DecidableEq A] {s : A → ℂ}
    (h : ∀ a, s a ≠ 0) : Surj (diagonal s) :=
  .of_right (inverse_diagonal h).1

lemma latRun_diagonal {s : ∀ i, ((belt P m) i × X i) → ℂ}
    (h : ∀ i a, s i a ≠ 0) :
    latRun p (x.push ((belt P m).toFrame.prod X) _ (fun i => surj_diagonal (h i))) =
      (latRun p x).push ((rack m).toFrame.prod X)
        (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id))
        (fun i => surj_diagonal (fun _ => h i _)) := by
  symm
  apply Lat.push_eq_of_inverse
    (N := fun i => diagonal ((fun a => (s i a)⁻¹) ∘ Prod.map (port p (m i)) id))
  · intro i
    exact (inverse_diagonal (s := s i ∘ _) (fun _ => h i _)).1
  · exact latRun_diagonal_arrow (s := s) p x (x.arrow_push ..)
  · apply latRun_diagonal_arrow
    apply Lat.push_arrow.mpr
    exact x.arrow_one.congr (.of_forall fun i => (inverse_diagonal (h i)).2.symm)

lemma latRun_monotone (h : x.Arrow x (fun i => slide P (m i) ⊗ₖ 1)) :
    Monotone (fun p : Fin P => latRun p x) := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun j => ?_
    rw [← Lat.arrow_one_iff]
    apply latRun_natural _ x _ x h
    intro i
    obtain ⟨D,hD,hd⟩ := slide_cut (p := j.castSucc) (q := j.succ) (m i) rfl
    refine ⟨D ⊗ₖ 1, ?_, ?_⟩
    · rw [blot, blot, ← mul_kronecker_mul, ← mul_kronecker_mul, hD]
    · rw [read, read, Pi.one_apply, Matrix.one_mul, ← mul_kronecker_mul,
        hd, Matrix.one_mul]

lemma latRun_antitone (h : x.Arrow x (fun i => spin P (m i) ⊗ₖ 1)) :
    Antitone (fun p : Fin P => latRun p x) := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    refine Fin.antitone_iff_succ_le.mpr fun j => ?_
    rw [← Lat.arrow_one_iff]
    apply latRun_natural _ x _ x h
    intro i
    obtain ⟨D,hD,hd⟩ := spin_cut (p := j.castSucc) (q := j.succ) (m i) rfl
    refine ⟨D ⊗ₖ 1, ?_, ?_⟩
    · rw [blot, blot, ← mul_kronecker_mul, ← mul_kronecker_mul, hD]
    · rw [read, read, Pi.one_apply, Matrix.one_mul, ← mul_kronecker_mul,
        hd, Matrix.one_mul]

lemma latRun_arrow {Y : Frame ι} (a : Lat W d Y)
    {M} (h : a.Arrow x M)
    (hz : ∀ i j b c, j.val < p.val * m i → M i (j,b) c = 0) :
    a.Arrow (latRun p x)
      (fun i => (M i).submatrix (Prod.map (port p (m i)) id) id) := by
  choose D h₁ h₂ using fun i => factor p (m i) (M i) (hz i)
  have htail : a.Arrow (latTail p x) D := by
    apply Lat.arrow_pull.mpr
    exact h.congr (.of_forall fun i => (h₁ i).symm)
  exact (((latTail p x).arrow_push _ _ (read_surj p m X)).comp htail).congr
    (.of_forall h₂)

lemma latRun_rescale {e} (h : W.Fits d e) :
    (latRun p x).rescale h = latRun p (x.rescale h) := by
  rw [latRun, Lat.rescale_push, latTail, Lat.rescale_pull]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.Window

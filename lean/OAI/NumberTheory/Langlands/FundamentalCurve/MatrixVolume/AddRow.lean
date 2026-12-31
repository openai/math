module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Layout

/-! Volume with one more row. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}

variable {σ τ' : Type} {r : Rows n ι τ} {p N : κ → ℕ}

namespace Rows

def more (r : Rows n ι τ) (t : Ticket n ι) : Rows n ι (τ ⊕ Unit) :=
  Sum.elim r fun _ => t

lemma Ok.more (h : Ok A r) {t : Ticket n ι} (ht : t.Ok A) : Ok A (r.more t) := by
  rintro (i|i)
  · exact h i
  · exact ht

end Rows

def turn (x : ι → Mat n) (U : Mat n) := fun i => x i * U

lemma Column.turn (h : Column A x) {U : Mat n} (hU : U ∈ A) :
    Column A (turn x U) :=
  fun i => A.mul_mem (h i) hU

def column (D : Sq n ι) (i : ι) : ι → Mat n := fun j => D j i

lemma Herm.column (h : Herm A D) (i : ι) : Column A (column D i) := h.over.column i

namespace Laws

variable (L : Laws A a V)

open Classical in
def U (L : Laws A a V) (N : ℝ) : Mat n :=
  if h : 0 < N then (L.scale N h).choose else 1

lemma U_mem (N : ℝ) : L.U N ∈ A := by
  rw [U]
  split
  · exact (L.scale N ‹_›).choose_spec.1
  · exact A.one_mem

lemma U_unit (N : ℝ) : L.U N * star (L.U N) = 1 := by
  rw [U]
  split
  · exact (L.scale N ‹_›).choose_spec.2.1
  · simp

lemma sqr_turn (x : ι → Mat n) (N : ℝ) : sqr (turn x (L.U N)) = sqr x := by
  ext i j : 1
  simp only [sqr, of_apply, turn, star_mul, mul_assoc]
  rw [← mul_assoc (L.U N), U_unit, one_mul]

def special (L : Laws A a V) (i : ι) (N w : ℝ) : Ticket n ι :=
  ⟨i, star (L.U N), 1, w⟩

lemma ok_special (i : ι) (N w : ℝ) : Ticket.Ok A (L.special i N w) :=
  ⟨star_mem (L.U_mem N), by simp [special,U_unit], zero_le_one⟩

variable [Fintype τ]

include L

lemma more (hr : Rows.Ok A r) (hd : Herm A D) {t} (ht : Ticket.Ok A t) :
    V.v ((r.more t).mat a D) =
      V.v (augment a (r.mat a D)
        (turn (r.push (column D t.tag)) (star t.c)) (t.mass * width a D t.tag + t.w)) := by
  refine L.congr ((hr.more ht).herm hd _) ((hr.herm hd _).augment
    ((hr.push (hd.column _)).turn (star_mem ht.mem)) ..) ?_
  constructor
  · rintro (i|i)
    · simp [Rows.mat,Rows.more,augment,attach]
    · simp [Rows.mat,Rows.more,augment,attach]
      apply mul_left_cancel₀ L.pos.ne'
      rw [← theta_add, Rows.width_entry L.n_pos L.pos.ne' ht, width_diag L.n_pos L.pos.ne']
  · rintro (i|i) (j|j) h
    · simp [Rows.mat,Rows.more,augment,attach, h, ne_of_apply_ne _ h]
    · simp [Rows.mat,Rows.more,augment,attach,turn,Rows.push,column]
    · simp [Rows.mat,Rows.more,augment,attach,turn,Rows.push,column,mul_assoc,hd.1.apply]
    · exact (h rfl).elim

lemma more_special (hr : Rows.Ok A r) (hd : Herm A D) (i : ι) (N w : ℝ) :
    V.v ((r.more (L.special i N w)).mat a D) =
      V.v (augment a (r.mat a D)
        (turn (r.push (column D i)) (L.U N)) (width a D i + w)) := by
  simpa [special] using L.more hr hd (L.ok_special i N w)

lemma more_scale (hr : Rows.Ok A r) (hd : Herm A D) (i : ι) {N : ℝ} (hN : 0 < N) (w : ℝ) :
    N * V.v ((r.more (.basic i (Real.sqrt N)⁻¹ w)).mat a D) =
      V.v ((r.more (L.special i N (N*w))).mat a D) := by
  let t := Ticket.basic (n := n) i (Real.sqrt N)⁻¹ w
  have ht : Ticket.Ok A t := Ticket.ok_basic ..
  rw [L.more hr hd ht, L.more_special hr hd i,
    ← (L.scale N hN).choose_spec.2.2 (hr.herm hd _) _
      ((hr.push (hd.column t.tag)).turn (star_mem ht.mem))]
  congr 2
  · funext j
    simp [turn,t,Ticket.basic,U,hN,smul_smul, Real.sqrt_ne_zero'.mpr hN]
  · simp [t,Ticket.basic, inv_pow, Real.sq_sqrt hN.le]
    field_simp

lemma reindex_rows {s : Rows n κ σ} (hr : Rows.Ok A r) (hd : Herm A D)
    (e : σ ≃ τ) (p : κ → ι) (h : ∀ i, r (e i) = Ticket.map p (s i)) :
    V.v (s.mat a (D.submatrix p p)) = V.v (r.mat a D) := by
  rw [← L.perm e (hr.herm hd a)]
  congr 1
  ext i j : 1
  simp [Rows.mat,h,Ticket.map]
  split_ifs with he hf hf
  · rfl
  · exact (hf (congrArg e he)).elim
  · exact (he (e.injective hf)).elim
  · rfl

lemma perm_rows {s : Rows n ι σ} (hr : Rows.Ok A r) (hd : Herm A D)
    (e : σ ≃ τ) (h : ∀ i, r (e i) = s i) :
    V.v (s.mat a D) = V.v (r.mat a D) :=
  L.reindex_rows hr hd e id h

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

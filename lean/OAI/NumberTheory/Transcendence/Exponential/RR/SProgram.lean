module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SSpec
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords

/-!
# Response matrices and scalar programs

Define the regular jet response. A scalar program combines it with
scalar jet operations to form the instruction or a variant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries
open scoped Kronecker

variable {V H W U : Type} {L m n : ℕ}
variable {k k' : Type*} [CommRing k] [CommRing k']

/-- Hankel with columns reversed (tail of Toeplitz). -/
def tail (m n : ℕ) (A : Matrix V H (PowerSeries k)) :
    Matrix (V × Fin m) (H × Fin n) k :=
  .of fun i j => coeff (n + i.2.val - j.2.val) (A i.1 j.1)

def Port.rsp [Fintype H] (F : Port V H k) (m n : ℕ) :
    Matrix (V × Fin m) (V × Fin n) k :=
  tail m n F.a * jetMat n F.b

lemma tail_map (m n : ℕ) (A : Matrix V H (PowerSeries k)) (σ : k →+* k') :
    tail m n (A.map (PowerSeries.map σ)) = (tail m n A).map σ := by ext; simp [tail]

lemma Port.rsp_map [Fintype H] (F : Port V H k) (m n : ℕ) (σ : k →+* k') :
    (F.map σ).rsp m n = (F.rsp m n).map σ := by
  simp [Port.rsp, Port.map, tail_map, jetMat_map, Matrix.map_mul]

section Kronecker

variable {X Y Z : Type}

def dup (V : Type) [DecidableEq V] (M : Matrix X Y k) :
    Matrix (V × X) (V × Y) k :=
  1 ⊗ₖ M

lemma dup_mul (V : Type) [Fintype V] [DecidableEq V] [Fintype Y]
    (M : Matrix X Y k) (N : Matrix Y Z k) :
    dup V (M * N) = dup V M * dup V N := by
  rw [dup, dup, dup, ← mul_kronecker_mul, Matrix.one_mul]

lemma map_dup (V : Type) [DecidableEq V] (M : Matrix X Y k) (σ : k →+* k') :
    (dup V M).map σ = dup V (M.map σ) := by
  ext; simp [dup, one_apply, apply_ite σ]

lemma amplify_mul (W : Type) [Fintype W] [DecidableEq W] [Fintype V] [Fintype Y]
    (M : Matrix (U × X) (V × Y) k) (N : Matrix (V × Y) (H × Z) k) :
    amplify W (M * N) = amplify W M * amplify W N := by
  unfold amplify
  rw [← MatrixApprox.reindex_mul, ← mul_kronecker_mul, Matrix.one_mul]

lemma amplify_add (W : Type) [DecidableEq W]
    (M N : Matrix (U × X) (V × Y) k) :
    amplify W (M + N) = amplify W M + amplify W N := by
  unfold amplify
  rw [kronecker_add]; rfl

lemma amplify_kronecker (W : Type) [DecidableEq W]
    (M : Matrix V U k) (N : Matrix X Y k) :
    amplify W (M ⊗ₖ N) = dup W M ⊗ₖ N := by
  unfold amplify; rw [← kronecker_assoc]; rfl

lemma amplify_dup (W V : Type) [DecidableEq W] [DecidableEq V] (M : Matrix X Y k) :
    amplify W (dup V M) = dup (W × V) M := by
  rw [dup, amplify_kronecker, dup, one_kronecker_one]; rfl

variable [Fintype V] [Fintype U]

def wide (C : Coord U V k) (X : Type) [Fintype X] :
    Coord (U × X) (V × X) k :=
  C.kronecker (Coord.refl k X)

variable [Fintype X] [Fintype Y]

lemma wide_mat (C : Coord U V k) [DecidableEq X] :
    (wide C X).mat = C.mat ⊗ₖ 1 := by simp [wide]

lemma wide_inv (C : Coord U V k) [DecidableEq X] :
    (wide C X).inv = C.inv ⊗ₖ 1 := by simp [wide]

lemma wide_comp [Fintype W] (C : Coord U V k) (D : Coord V W k) :
    wide (C.comp D) X = (wide C X).comp (wide D X) := by
  classical
  apply Coord.ext
  rw [Coord.comp_mat, wide_mat, wide_mat, wide_mat,
    ← mul_kronecker_mul, Matrix.one_mul]; rfl

lemma wide_dup [DecidableEq U] [DecidableEq V] (C : Coord U V k) (M : Matrix X Y k) :
    (wide C X).change (wide C Y) (dup V M) = dup U M := by
  simp [wide, dup, Coord.kronecker_change]

end Kronecker

structure Program (L m n : ℕ) (k : Type*) where
  u : Matrix (Fin L) (Fin L) k
  v : Matrix (Fin L) (Fin m) k
  w : Matrix (Fin n) (Fin L) k

namespace Program

def map (p : Program L m n k) (σ : k →+* k') : Program L m n k' :=
  ⟨p.u.map σ, p.v.map σ, p.w.map σ⟩

def rewire {m' n' : ℕ} (p : Program L m n k)
    (A : Matrix (Fin m) (Fin m') k) (B : Matrix (Fin n') (Fin n) k) :
    Program L m' n' k :=
  ⟨p.u, p.v * A, B * p.w⟩

lemma map_rewire {m' n' : ℕ} (p : Program L m n k)
    (A : Matrix (Fin m) (Fin m') k) (B : Matrix (Fin n') (Fin n) k) (σ : k →+* k') :
    (p.rewire A B).map σ = (p.map σ).rewire (A.map σ) (B.map σ) := by
  simp [rewire, map, Matrix.map_mul]

variable [Fintype V] [DecidableEq V] [Fintype H]

def exec (p : Program L m n k) (M : Matrix (V × Fin m) (V × Fin n) k) : Gate V L k :=
  dup V p.u + dup V p.v * M * dup V p.w

def run (p : Program L m n k) (F : Port V H k) : Gate V L k :=
  p.exec (F.rsp m n)

lemma run_map (p : Program L m n k) (F : Port V H k) (σ : k →+* k') :
    (p.map σ).run (F.map σ) = (p.run F).map σ := by
  simp [run, exec, map, Port.rsp_map, Matrix.map_add, Matrix.map_mul, map_dup]

lemma exec_rewire {m' n' : ℕ} (p : Program L m n k)
    (A : Matrix (Fin m) (Fin m') k) (B : Matrix (Fin n') (Fin n) k)
    (M : Matrix (V × Fin m') (V × Fin n') k) :
    (p.rewire A B).exec M = p.exec (dup V A * M * dup V B) := by
  simp [exec, rewire, dup_mul, Matrix.mul_assoc]

lemma change_exec [Fintype U] [DecidableEq U] (C : Coord U V k) (p : Program L m n k)
    (M : Matrix (V × Fin m) (V × Fin n) k) :
    (wide C _).change (wide C _) (p.exec M) =
      p.exec ((wide C _).change (wide C _) M) := by
  unfold exec
  rw [Coord.change_add, wide_dup, Coord.change_mul _ (wide C _), wide_dup,
    Coord.change_mul _ (wide C _), wide_dup]

lemma amplify_exec (W : Type) [Fintype W] [DecidableEq W] (p : Program L m n k)
    (M : Matrix (V × Fin m) (V × Fin n) k) :
    amplify W (p.exec M) = p.exec (amplify W M) := by
  simp [exec, amplify_add, amplify_mul, amplify_dup]

end Program

open Real (exp log)

/-- A nonnegative dimension charge. -/
structure Charge (V : Type) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  width : Width V p

variable {E : Type*} [NormedField E] {a b c p : ℝ}

namespace Charge

lemma mono (h : Charge V a) (hle : a ≤ b) : Charge V b :=
  ⟨h.nonneg.trans hle, le_trans h.width (Real.exp_le_exp.mpr hle)⟩

lemma product (h : Charge V a) (h' : Charge W b) : Charge (V × W) (a+b) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_⟩
  rw [Width, Nat.card_prod, Nat.cast_mul, Real.exp_add]
  exact mul_le_mul h.width h'.width (by positivity) (by positivity)

lemma of_le (h : (Nat.card V : ℝ) ≤ a) : Charge V a :=
  ⟨(Nat.cast_nonneg _).trans h, h.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp a))⟩

lemma fin (h : (n : ℝ) ≤ a) : Charge (Fin n) a := of_le (by simpa)

lemma card [Fintype V] (h : Charge V a) : Fintype.card V ≤ exp a := by
  simpa [Width, Nat.card_eq_fintype_card] using h.width

lemma log [Fintype V] (h : Charge V a) : log (Fintype.card V) ≤ a := by
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h0|h0
  · rw [← h0, Real.log_zero]; exact h.nonneg
  exact (Real.log_le_iff_le_exp h0).mpr h.card

lemma coord [Fintype V] [Fintype U] (C : Coord U V E) (h : Charge V a) :
    Charge U a :=
  ⟨h.nonneg, by simpa [Width, Nat.card_eq_fintype_card, C.card] using h.width⟩

lemma right [Fintype V] [Fintype W] [Nonempty V] (h : Charge (V × W) a) :
    Charge W a :=
  ⟨h.nonneg, by
    refine le_trans (Nat.cast_le.mpr ?_) h.width
    simpa [Nat.card_prod, Nat.card_eq_fintype_card] using
      Nat.mul_le_mul_right (Fintype.card W) (Fintype.card_pos (α := V))⟩

lemma mul [Fintype V] (h : Charge V p)
    {A : Matrix W V E} {B : Matrix V U E} (hA : MatSmall a A) (hB : MatSmall b B) :
    MatSmall (a + b + p) (A * B) :=
  (hA.mul hB).mono (by gcongr; exact h.log)

open scoped Matrix.Norms.Frobenius in
lemma frobenius [Fintype V] (h : Charge V p) {A : Matrix V V ℂ} (hA : MatSmall a A) :
    ‖A‖ ≤ exp (a+p) := by
  rw [frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  norm_num
  refine ⟨by positivity, ?_⟩
  apply le_trans (b := ∑ _i : V, ∑ _j : V, (exp a)^2)
  · gcongr
    exact hA _ _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [add_comm, Real.exp_add, mul_pow, sq (exp p), mul_assoc]
  gcongr <;> exact h.card

end Charge

lemma dup_small (V : Type) [DecidableEq V] {M : Matrix W U E} (h : MatSmall a M) :
    MatSmall a (dup V M) := by
  rw [← zero_add a]
  exact MatSmall.one.kronecker h

lemma amplify_small (W : Type) [DecidableEq W] {X Y : Type}
    {M : Matrix (V × X) (U × Y) E} (h : MatSmall a M) :
    MatSmall a (amplify W M) :=
  (dup_small W h).reindex _ _

lemma wide_small (X : Type) [Fintype X] [Fintype U] [Fintype V] {C : Coord U V E}
    (h : C.Small a) : (wide C X).Small a := by
  rw [← add_zero a]
  exact h.kronecker Coord.refl_small

namespace Program

structure Small (a : ℝ) (p : Program L m n E) : Prop where
  u : MatSmall a p.u
  v : MatSmall a p.v
  w : MatSmall a p.w

variable [Fintype V] [DecidableEq V] {r : ℝ} {p : Program L m n E}
  {M M' : Matrix (V × Fin m) (V × Fin n) E}

lemma Small.exec (hp : p.Small a) (h : MatSmall b M)
    (hV : Charge V a) (hm : (m:ℝ) ≤ a) (hn : (n:ℝ) ≤ a) (hb : 0 ≤ b) :
    MatSmall (6*a + b + 1) (p.exec M) :=
  ((dup_small V hp.u).add ((hV.product (.fin hn)).mul
    ((hV.product (.fin hm)).mul (dup_small V hp.v) h) (dup_small V hp.w))).mono (by
      gcongr; rw [max_le_iff]; constructor <;> linarith [hV.nonneg])

lemma Small.near (hp : p.Small a) (h : Near r b M M')
    (hV : Charge V a) (hm : (m:ℝ) ≤ a) (hn : (n:ℝ) ≤ a) :
    Near r (6*a + b) (p.exec M) (p.exec M') := by
  simp only [Program.exec, Near, add_sub_add_left_eq_sub]
  exact ((h.mul_left (dup_small V hp.v)).mul_right (dup_small V hp.w)).mono le_rfl (by
    linarith [(hV.product (.fin hm)).log, (hV.product (.fin hn)).log])

end Program

lemma LightArch.jet_b {P R : ℝ} {d : ℕ} {F : Port V H ℂ}
    (h : LightArch P R d F) (hd : 0 ≤ R^d) (n : ℕ) :
    MatSmall ((P + n) * R^d) (jetMat n F.b) := by
  intro i j
  rw [jetMat_apply]
  split
  · exact (h.b _ _ _).trans (Real.exp_le_exp.mpr (by gcongr; omega))
  · rw [norm_zero]
    positivity

/-- Response operator size in terms of the width and local jets. -/
lemma LightArch.rsp_small [Fintype H]
    {P R H' : ℝ} {d : ℕ} {F : Port V H ℂ} (h : LightArch P R d F)
    (hP : 0 ≤ P) (hD : 1 ≤ R^d)
    (hH : Charge H P) (hp : P ≤ H') (hm : (m:ℝ) ≤ H') (hn : (n:ℝ) ≤ H') :
    MatSmall (8*H'*R^d) (F.rsp m n) := by
  have hd : 0 ≤ R^d := by linarith
  have ha : MatSmall (3*H'*R^d) (tail m n F.a) := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    exact (h.a i k _).trans (Real.exp_le_exp.mpr (by
      apply mul_le_mul_of_nonneg_right _ hd
      have : ((n+j.val-l.val : ℕ):ℝ) ≤ n + (m:ℝ) := by exact_mod_cast (by omega)
      linarith))
  exact ((hH.product (.fin hn)).mul ha (h.jet_b hd n)).mono (by nlinarith)

end OAI.NumberTheory.Transcendence.Exponential.RR.S

module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Averages

/-!
# Row scores painted diagonally

A panel turns scalar values (one per color) into row states. This
elementary case will power general state painting.

Each score list gives an admissible diagonal *up to overall
translation*. We bundle a door with a translation; its matrix includes
the temperature-exponential of the translation. This notation pays
off when matching matrices, including across tensor products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

open LatticeAction MatrixIso

/-- Temperature-exponential factor. -/
def fac (w : ThermalScale ι) (i : ι) (t : ℝ) : ℂ :=
  (Real.exp (t / w.temp i) : ℂ)

@[simp]
theorem fac_zero (i) : fac w i 0 = 1 := by simp [fac]

theorem fac_add (i) (s t : ℝ) : fac w i (s + t) = fac w i s * fac w i t := by
  rw [fac, add_div, Real.exp_add, Complex.ofReal_mul]
  rfl

theorem norm_fac (i) (s : ℝ) : ‖fac w i s‖ = Real.exp (s / w.temp i) := by
  simp [fac, -Complex.ofReal_exp]

/-- A shifted gate. -/
structure SG (A B : ThermalReg w) where
  d : A ⇝ B
  t : ℝ

namespace SG

variable {C : ThermalReg w}

def mat (g : SG A B) (i : ι) : Matrix (B i) (A i) ℂ :=
  fac w i g.t • g.d.mat i

def lift (d : A ⇝ B) : SG A B := ⟨d, 0⟩

def iden (A : ThermalReg w) : SG A A := lift idG

def add (g : SG A B) (t : ℝ) : SG A B := ⟨g.d, g.t + t⟩

def seq (g : SG A B) (h : SG B C) : SG A C :=
  ⟨g.d ⨟ h.d, g.t + h.t⟩

def par (g : SG M N) (h : SG A B) : SG (M ◇ A) (N ◇ B) :=
  ⟨g.d ⨷ h.d, g.t + h.t⟩

@[simp]
theorem mat_lift (d : A ⇝ B) (i) : (lift d).mat i = d.mat i := by simp [lift, mat]

@[simp]
theorem mat_iden (i) : (iden A).mat i = 1 := by simp [iden]

theorem mat_add (g : SG A B) (t : ℝ) (i) :
    (g.add t).mat i = fac w i t • g.mat i := by
  simp only [mat, add, smul_smul]
  rw [add_comm, fac_add]

theorem mat_seq (g : SG A B) (h : SG B C) (i) :
    (g.seq h).mat i = h.mat i * g.mat i := by
  simp only [mat, seq, MatrixIso.mat_seq, fac_add]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem mat_par (g : SG M N) (h : SG A B) (i) :
    (g.par h).mat i = g.mat i ⊗ₖ h.mat i := by
  simp only [mat, par, MatrixIso.mat_par, fac_add]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

def act (g : SG A B) (x : X A) : X B :=
  shift (run g.d x) g.t

@[simp]
theorem act_lift (d : A ⇝ B) (x : X A) : (lift d).act x = run d x :=
  shift_zero _

@[simp]
theorem act_iden (x : X A) : (iden A).act x = x :=
  (act_lift _ _).trans (run_id _)

theorem act_add (g : SG A B) (t : ℝ) (x : X A) :
    (g.add t).act x = shift (g.act x) t :=
  (shift_shift _ _ _).symm

section
variable [LatticeAction X]

theorem act_seq (g : SG A B) (h : SG B C) (x : X A) :
    (g.seq h).act x = h.act (g.act x) := by
  simp only [act, seq, run_shift, shift_shift]
  rw [run_seq]

theorem act_par (g : SG M N) (h : SG A B) (x : X M) (y : X A) :
    (g.par h).act (x ⊠ y) = g.act x ⊠ h.act y := by
  simp only [act, par]
  rw [run_par, pack_shift, shift_pack, shift_shift]

end

variable [∀ A, MetricSpace (X A)] [Anchor X] [Gallery X]

/-- Tropical triangle-type inequality from a matrix difference identity. -/
theorem exchange (g h j k : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i - h.mat i = j.mat i - k.mat i)
    (x : X A) :
    g.act x ≤ h.act x ⊔ j.act x ⊔ k.act x := by
  refine (shift_mono_left g.t (Gallery.span g.d h.d j.d k.d
    (h.t - g.t) (j.t - g.t) (k.t - g.t) ?_ x)).trans_eq ?_
  · filter_upwards [he] with i hi
    refine ⟨fac w i (h.t - g.t), fac w i (j.t - g.t), -fac w i (k.t - g.t),
      (norm_fac ..).le, (norm_fac ..).le, by rw [norm_neg, norm_fac], ?_⟩
    have pack (a : SG A B) :
        fac w i (a.t - g.t) • a.d.mat i = fac w i (-g.t) • a.mat i := by
      rw [mat, smul_smul, ← fac_add, add_comm, ← sub_eq_add_neg]
    rw [neg_smul, pack, pack, pack, ← smul_add, ← smul_neg, ← smul_add]
    have hh : h.mat i + j.mat i + -k.mat i = g.mat i := by
      rw [add_assoc, ← sub_eq_add_neg, ← hi]; abel
    rw [hh, ← pack, sub_self, fac_zero, one_smul]
  · simp only [shift_sup, shift_shift, sub_add_cancel, act]

private theorem act_le (g h : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i = h.mat i) (x : X A) :
    g.act x ≤ h.act x :=
  (g.exchange h h h (he.mono fun i hi => by rw [hi]) x).trans (by simp)

theorem act_eq (g h : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i = h.mat i) (x : X A) :
    g.act x = h.act x :=
  le_antisymm (g.act_le h he x) (h.act_le g (he.mono fun _ hi => hi.symm) x)

variable [Light (X B)]

private theorem below_of (g h : ℝ → SG A B) (a b : SG A B)
    (he : ∀ r, ∀ᶠ i in w.U, (g r).mat i - (h r).mat i =
      (a.add (-r)).mat i - (b.add (-r)).mat i)
    (x : X A) (y : X B)
    (hh : Below (fun r => (h r).act x) (fun _ => y)) :
    Below (fun r => (g r).act x) (fun _ => y) :=
  (Below.of_eventually (.of_forall fun r => by
    simpa only [act_add] using exchange _ _ _ _ (he r) x)).trans
    ((hh.join (.negligible (a.act x) y)).join (.negligible (b.act x) y))

/-- Exchange gates under a decaying matrix difference, preserving
an asymptotic comparison with a fixed state. -/
theorem below_iff (g h : ℝ → SG A B) (a b : SG A B)
    (he : ∀ r, ∀ᶠ i in w.U, (g r).mat i - (h r).mat i =
      (a.add (-r)).mat i - (b.add (-r)).mat i)
    (x : X A) (y : X B) :
    Below (fun r => (g r).act x) (fun _ => y) ↔
      Below (fun r => (h r).act x) (fun _ => y) :=
  ⟨below_of h g b a (fun r => (he r).mono fun _ hi => by rw [← neg_sub, hi, neg_sub]) x y,
   below_of g h a b he x y⟩

end SG

namespace Panel

variable [Finite J] [Finite K]
variable (p : Panel M J) (q : Panel N K)

/-- Shifted diagonal gate with given scores. -/
def keys (s : J → ℝ) : SG M M :=
  ⟨MatrixIso.dial M (p.admissible s), p.avg s⟩

theorem mat_keys (s : J → ℝ) (i) :
    (p.keys s).mat i =
      Matrix.diagonal (fun k => fac w i (s (p.color i k))) := by
  simp only [SG.mat, keys, MatrixIso.mat_dial, MatrixIso.expDiag]
  rw [← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  change fac w i _ * fac w i _ = _
  rw [← fac_add, add_sub_cancel]

variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

/-- Row state from one real value per color. -/
def row (s : J → ℝ) : X M :=
  (p.keys s).act (basePt M)

theorem vol_row [LatticeAction X] (s : J → ℝ) :
    vol (p.row X s) = vol (basePt M : X M) + p.avg s := by
  rw [row, SG.act, vol_shift, vol_run]
  rfl

variable [Gallery X]

theorem row_shift (s : J → ℝ) (r : ℝ) :
    p.row X (fun j => s j + r) = shift (p.row X s) r := by
  rw [row, row, ← SG.act_add]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_add, mat_keys, mat_keys, ← Matrix.diagonal_smul]
  exact congrArg Matrix.diagonal (funext fun k => by rw [add_comm, fac_add]; rfl)

theorem row_zero :
    p.row X (fun _ => 0) = basePt M := by
  rw [row]
  refine (SG.act_eq _ (SG.iden M) (.of_forall fun i => ?_) _).trans (SG.act_iden _)
  simp [mat_keys]

theorem row_const (r : ℝ) :
    p.row X (fun _ => r) = shift (basePt M) r := by
  simpa only [zero_add, row_zero] using p.row_shift X (fun _ => 0) r

variable [LatticeAction X]

theorem row_le (p' : Panel M K) {s : J → ℝ} {t : K → ℝ}
    (h : ∀ i k, s (p.color i k) ≤ t (p'.color i k)) :
    p.row X s ≤ p'.row X t :=
  ((phaseInvariant_base X M).matching Gallery.span).mono
    (p.admissible s) (p'.admissible t) (p.avg s) (p'.avg t)
    (fun i k => by simpa using h i k)

theorem row_mono {s t : J → ℝ} (h : ∀ j, s j ≤ t j) :
    p.row X s ≤ p.row X t :=
  p.row_le X p (fun _ _ => h _)

theorem row_sup (s t : J → ℝ) :
    p.row X (s ⊔ t) = p.row X s ⊔ p.row X t :=
  ((phaseInvariant_base X M).matching Gallery.span).join
    (p.admissible (s ⊔ t)) (p.admissible s) (p.admissible t)
    (p.avg (s ⊔ t)) (p.avg s) (p.avg t) (by simp)

theorem row_pack (s : J → ℝ) (t : K → ℝ) :
    p.row X s ⊠ q.row X t =
      (p.prod q).row X (fun j => s j.1 + t j.2) := by
  rw [row, row, ← SG.act_par, row, Anchor.base_pair]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_par, mat_keys, mat_keys, Matrix.diagonal_kronecker_diagonal, mat_keys]
  exact congrArg Matrix.diagonal (funext fun k => (fac_add ..).symm)

theorem run_perm_row (s : J → ℝ) (e : ∀ i, M i ≃ N i) :
    run (MatrixIso.perm e) (p.row X s) = (p.reindex e).row X s := by
  rw [← SG.act_lift, row, ← SG.act_seq, row,
      ← run_perm_base (A := M) X e, ← SG.act_lift, ← SG.act_seq]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_seq, SG.mat_seq, SG.mat_lift, mat_perm, mat_keys, mat_keys]
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.pmat_apply]
  split_ifs with h
  · rw [one_mul, mul_one, ← h]; rfl
  · rw [zero_mul, mul_zero]

/-- Shifted copies of the base point on the individual colors correspond
to the row state on the whole register. -/
private def RowRelation (x : J → X M) (y : X M) : Prop :=
  ∃ s : J → ℝ, x = (fun j => shift (basePt M) (s j)) ∧ y = p.row X s

private theorem meterRow : p.Meter 0 (p.RowRelation X) where
  sup := by
    rintro _ _ _ _ ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    refine ⟨s ⊔ t, funext fun j => ?_, (p.row_sup X s t).symm⟩
    exact ((shift_mono_right _).map_sup (s j) (t j)).symm
  slide := by
    rintro _ _ ⟨s, rfl, rfl⟩ t
    exact ⟨_, funext fun _ => shift_shift .., (p.row_shift X s t).symm⟩
  cost := by
    rintro _ _ ⟨s, rfl, rfl⟩
    simp only [vol_row, vol_shift, avg_add, avg_const, zero_add]

variable [∀ A, Priced (X A)]

theorem row_dist_sq (s t : J → ℝ) :
    dist (p.row X s) (p.row X t) ^ 2 = p.avg (fun j => (s j - t j) ^ 2) := by
  simpa only [dist_shift_left, Real.dist_eq, sq_abs] using
    (p.meterRow X).dist_sq ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩

variable [∀ A, CAT.Space (X A)] [IsometricGates X]

private theorem dss {Y : Type*} [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y]
    (x y : Y) (a b : ℝ) :
    dist (shift x a) (shift y b) ^ 2 =
      dist x y ^ 2 + (a - b)^2 + 2 * (vol x - vol y) * (a - b) := by
  rw [← dist_shift _ _ (-b), shift_neg_cancel, shift_shift,
    dist_shift_sq, ← sub_eq_add_neg]
  ring

/-- Packing row-states with another wire. Centered rows are
balanced, so the only interference is via volume. -/
theorem row_pack_dist_sq (s t : J → ℝ) (x y : X A) :
    dist (p.row X s ⊠ x) (p.row X t ⊠ y) ^ 2 =
      p.avg (fun j => dist (shift x (s j)) (shift y (t j)) ^ 2) := by
  let z (r) : X M := run (p.keys r).d (basePt M)
  have row (r) : p.row X r = shift (z r) (p.avg r) := rfl
  have bal (r) : Balanced (basePt M) (z r) := Anchor.run_balanced _
  simp only [dss, p.avg_add, p.avg_mul, p.avg_sub, p.avg_const]
  have hv : vol (z s) = vol (z t) := by simp only [z, vol_run]
  rw [← p.row_dist_sq X s t, row, row, dss, hv, sub_self, mul_zero, zero_mul, add_zero]
  rw [shift_pack, ← pack_shift, shift_pack, ← pack_shift,
      ((bal s).symm.trans (bal t)).sq_pack_left, dss]
  ring

end Panel
end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

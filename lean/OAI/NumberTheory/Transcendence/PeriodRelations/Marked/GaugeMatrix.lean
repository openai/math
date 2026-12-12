module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.MatrixLimits

/-!
# Crossing argument: matrix lemma

A panel over a model has, in marked coordinates, a period-like
matrix Q, allowing action by gauges. We do not assume always
invertible, only on generic points with trivial gauge.

Along any tuned stream R, get a transfer matrix
A(R) = lim Q · Q(generic)⁻¹.
For matched streams L,R with L generic, we can form the crossing
matrix
C = A(L)⁻¹ · σ(A(R)),
where σ is any field endomorphism of ℂ.

The key consistency: an operation with matrix f in Betti coordinates
is respected by C, provided f is a rational step function and has
an algebraic dR matrix (compatibly with Q).

Later we'll use this consistency to show that the crossing matrices
come from a generic gauge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Filter Tame Matrix ModelQ ConstructibleMaps AlgebraicGeometry
open scoped Kronecker

variable {k : Type} [Field k] [CharZero k]
  {M N : ModelQ k} {s : k →+* ℂ}

abbrev Visit.generic (M : ModelQ k) (s : k →+* ℂ) : Visit M :=
  Visit.of s M.inc 1

/-- Tuned generic stream. -/
structure TuneGen (s : k →+* ℂ) where
  t : Stage → k →+* ℂ
  lens : Lens
  aligns : (Run.gen t).aligned s lens

abbrev TuneGen.tune (L : TuneGen s) : Tune s :=
  ⟨Run.gen L.t, L.lens, L.aligns⟩

structure Duo (s : k →+* ℂ) where
  L : TuneGen s
  R : Tune s
  same : Run.Match L.tune.toRun R.toRun
  σ : ℂ →+* ℂ

theorem TuneGen.compact [Tameness] (s : k →+* ℂ) (P : (k →+* ℂ) → Visit M → Prop)
    (h : ∀ (L : TuneGen s) (R : Tune s), Run.Match L.tune.toRun R.toRun →
      ∀ᶠ i in edge, P (L.t i) (R.visit M i)) :
    ∃ (N : ModelQ k) (e : M ≤ N) (f : (Sp N).pt ℂ → (k →+* ℂ)), Step f ∧
      ∀ v : Visit N, P (f v.pt) (v.res e) :=
  Run.compact P fun t R same =>
    let ⟨l,hl⟩ := (Run.gen t).exists_aligned s
    let ⟨r,hr⟩ := R.exists_aligned s
    h ⟨t,l,hl⟩ ⟨R,r,hr⟩ same

@[ext] structure Panel (M : ModelQ k) (n : Type) [DecidableEq n] [Fintype n] where
  Q : Visit M → Matrix n n ℂ
  unit (s : k →+* ℂ) : IsUnit (Q (.generic M s))

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

namespace Panel

variable (P : Panel M n) (R : Tune s)

abbrev restrict (e : M ≤ N) : Panel N n :=
  ⟨fun v => P.Q (v.res e), P.unit⟩

def transfer : Matrix n n ℂ :=
  mlim R.lens (fun i => P.Q (R.visit M i)) * (P.Q (.generic M s))⁻¹

def crossing (d : Duo s) : Matrix n n ℂ :=
  (P.transfer d.L.tune)⁻¹ * (P.transfer d.R).map d.σ

lemma transfer_restrict (e : M ≤ N) :
    (P.restrict e).transfer R = P.transfer R := by
  unfold transfer
  exact congrArg (· * _) (mlim_congr _ ((R.compat e).mono fun _ => congrArg P.Q))

lemma crossing_restrict (e : M ≤ N) (d : Duo s) :
    (P.restrict e).crossing d = P.crossing d := by
  simp only [crossing,transfer_restrict]

lemma transfer_Q :
    P.transfer R * P.Q (.generic M s) =
      mlim R.lens (fun i => P.Q (R.visit M i)) :=
  nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp (P.unit s))

lemma transfer_unit :
    IsUnit (P.transfer R) ↔ ∀ᶠ i in edge, IsUnit (P.Q (R.visit M i)) := by
  rw [← mlim_unit R.lens, ← transfer_Q]
  exact (P.unit s).mul_right_iff.symm

lemma gen_unit (L : TuneGen s) : IsUnit (P.transfer L.tune) :=
  (P.transfer_unit _).mpr (.of_forall fun _ => P.unit _)

lemma transfer_crossing (d : Duo s) :
    P.transfer d.L.tune * P.crossing d = (P.transfer d.R).map d.σ :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (P.gen_unit _))

lemma crossing_unit (d : Duo s) :
    IsUnit (P.crossing d) ↔ IsUnit (P.transfer d.R) := by
  refine ((P.gen_unit d.L).mul_left_iff (b := _)).symm.trans ?_
  rw [transfer_crossing, isUnit_iff_isUnit_det, ← show _ = det (Matrix.map _ _) from d.σ.map_det (P.transfer d.R), isUnit_iff_isUnit_det]
  simp

variable (U : Panel M m)

abbrev tensor : Panel M (n × m) where
  Q v := P.Q v ⊗ₖ U.Q v
  unit s := by
    rw [isUnit_iff_isUnit_det,det_kronecker]
    exact (((isUnit_iff_isUnit_det _).mp (P.unit s)).pow _).mul
      (((isUnit_iff_isUnit_det _).mp (U.unit s)).pow _)

lemma transfer_tensor : (P.tensor U).transfer R = P.transfer R ⊗ₖ U.transfer R := by
  simp only [transfer,mlim_kron,inv_kronecker, mul_kronecker_mul]

lemma crossing_tensor (d : Duo s) :
    (P.tensor U).crossing d = P.crossing d ⊗ₖ U.crossing d := by
  simp only [crossing,transfer_tensor,inv_kronecker,mul_kronecker_mul]
  congr 1
  exact Matrix.ext fun _ _ => map_mul d.σ _ _

/-- The relation between two panels: multiplication by f in
Betti coordinates corresponds to multiplication by an algebraic
matrix in dR coordinates, compatibly at all visits. -/
structure Related (f : (Sp M).pt ℂ → Matrix m n ℂ) : Prop where
  step : Step f
  absolute c : AbsoluteMat (f c)
  square : ∃ (N : ModelQ k) (e : M ≤ N) (D : Matrix m n N),
    ∀ v : Visit N, f (v.res e).pt * P.Q (v.res e) = U.Q (v.res e) * D.map v.c

variable {P U} {f : (Sp M).pt ℂ → Matrix m n ℂ}

lemma Related.transfer (h : Related P U f) :
    mlim R.lens (fun i => f (R.pt M i)) * P.transfer R = U.transfer R * f (M.point s) := by
  obtain ⟨N,e,D,sq⟩ := h.square
  have gen : f (M.point s) * P.Q (.generic M s) =
    U.Q (.generic M s) * D.map (s.comp N.inc) :=
    sq (.generic N s)
  let := (P.unit s).invertible
  apply mul_left_injective_of_invertible (P.Q (.generic M s))
  dsimp only
  rw [Matrix.mul_assoc, Matrix.mul_assoc, gen, ← Matrix.mul_assoc (U.transfer _),
    P.transfer_Q,U.transfer_Q,← R.mlim_eval D, ← mlim_mul, ← mlim_mul]
  apply mlim_congr
  filter_upwards [R.compat e] with i eq
  dsimp only [Run.pt]
  rw [← eq]
  exact sq _

theorem Related.crossing [Tameness] (h : Related P U f) (d : Duo s) :
    f (M.point s) * P.crossing d = U.crossing d * f (M.point s) := by
  obtain ⟨F,hl,hr⟩ := d.same.agree h.step
  have abs : AbsoluteMat F := by
    obtain ⟨_,rfl⟩ := hl.exists
    exact h.absolute _
  have left := h.transfer d.L.tune
  rw [mlim_congr _ hl,mlim_const _ abs] at left
  have right := h.transfer d.R
  rw [mlim_congr _ hr,mlim_const _ abs] at right
  have σ := congrArg (Matrix.map · d.σ) right
  rw [Matrix.map_mul,Matrix.map_mul,abs _, h.absolute _ _] at σ
  let := (U.gen_unit d.L).invertible
  apply mul_right_injective_of_invertible (U.transfer d.L.tune)
  dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← left, Matrix.mul_assoc,
    P.transfer_crossing,U.transfer_crossing,σ]

end Panel
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked

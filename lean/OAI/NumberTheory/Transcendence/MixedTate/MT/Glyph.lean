module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Folio
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Aligned families

A glyph is a family of triangular matrices with a common degree
function. If in a short exact sequence the two ends are glyphs, the
top quotient all in one degree and the bottom in strictly higher
degrees, then the extension is also a glyph (up to isomorphism, and
under the natural Hodge compatibility hypothesis).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Groups Matrix Folio
open Function (Injective Surjective Bijective)

structure Glyph (k : Type) [Field k] where
  n : FI
  deg : n → ℤ
  tm : (k →+* ℂ) → TMatrix n
  agrees (s) : (tm s).deg = deg

namespace Glyph

variable {k : Type} [Field k] (X Y : Glyph k) (s : k →+* ℂ)

abbrev obj : Folio k := ⟨X.n, fun s => (X.tm s).toSys⟩

abbrev tate (k : Type) [Field k] (a : ℤ) : Glyph k :=
  ⟨.of Unit, fun _=>a, fun _ => TMatrix.tate a, fun _=>rfl⟩

def void (k : Type) [Field k] : Glyph k :=
  ⟨.of Empty, fun _=>0, fun _=>⟨_, 1, fun i => isEmptyElim i⟩, fun _=>rfl⟩

abbrev sum : Glyph k :=
  ⟨.of _, Sum.elim X.deg Y.deg, fun s => (X.tm s).sum (Y.tm s), fun s => by
    rw [TMatrix.sum_deg, X.agrees, Y.agrees]⟩

theorem sum_obj : (X.sum Y).obj = X.obj.sum Y.obj :=
  congrArg (Folio.mk _) (funext fun _ => TMatrix.sum_toSys ..)

abbrev twistBy (w : ℤ) : Glyph k :=
  ⟨X.n, fun j => X.deg j + w, fun s => (X.tm s).twist w,
    fun _ => funext fun _ => by rw [TMatrix.twist_deg, X.agrees]⟩

theorem twist_iso (w : ℤ) :
    Nonempty (X.obj.tens (tate k w).obj ≅ (X.twistBy w).obj) := by
  refine reindex_iso (Equiv.prodPUnit _) (fun s => ?_)
  change ((X.tm s).toSys.tens (TMatrix.tate w).toSys).reindex _ = ((X.tm s).twist w).toSys
  rw [TMatrix.twist_toSys, TMatrix.tate_toSys, RSys.tateTwist, RSys.lineTwist_eq_tens]

end Glyph

namespace Align

open RSys

variable {x y z : Type} [DecidableEq x] [Fintype x] [DecidableEq y] [Fintype y]
  [DecidableEq z] [Fintype z]

abbrev act (X : HSys x) (t : HT) := X.dR X (X.T t).val

theorem diag (X : TMatrix x) (t) :
    act X.toSys t = diagonal (fun j => hodgeChar (-X.deg j, -X.deg j) t) := by
  rw [act, TMatrix.toSys_T, dR_eq_iff, Units.val_mul, Units.val_mul, TMatrix.toSys_P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, gradeUnit_val]
  congr 2
  funext j
  simp [hodgeChar_apply, mul_zpow, mul_comm]

theorem act_dR (X : HSys x) (Y : HSys y) (f) (t : HT) :
    f * (X.T t).val = (Y.T t).val * f ↔ X.dR Y f * act X t = act Y t * X.dR Y f := by
  rw [act, act, ← dR_mul, ← dR_mul, (X.dR_injective Y).eq_iff]

theorem act_vec (X : HSys x) (t : HT) {v : x → ℂ} {g}
    (h : v ∈ X.hodgePiece id g) :
    act X t *ᵥ (X.P.val *ᵥ v) = hodgeChar g t • (X.P.val *ᵥ v) := by
  rw [mulVec_mulVec, act, dR_comm, ← mulVec_mulVec, show (X.T t).val *ᵥ v = _ from mem_hodgePiece.mp h t, mulVec_smul]

/-- Any nonzero Hodge piece corresponds to a degree present. -/
theorem hasDegree {X : TMatrix x} {v g} (h : v ∈ X.toSys.hodgePiece id g) (nz : v ≠ 0) :
    ∃ j, g = (-X.deg j, -X.deg j) := by
  have nd : X.toSys.P.val *ᵥ v ≠ 0 := by
    rw [← mulVec_zero X.toSys.P.val]
    exact (minj_gl _).ne nz
  obtain ⟨j, nj⟩ := Function.ne_iff.mp nd
  refine ⟨j, hodgeChar_injective ?_⟩
  ext t
  have e := act_vec _ t h
  rw [diag] at e
  apply mul_right_cancel₀ nj
  simpa [-mulVec_mulVec, mulVec_diagonal] using congrFun e.symm j

variable {X : TMatrix x} {Y : TMatrix y} {M : HSys z} {a : ℤ}
variable {i : Matrix z x ℂ} {p : Matrix y z ℂ}

structure Case (X : TMatrix x) (Y : TMatrix y) (M : HSys z) (i : Matrix z x ℂ)
    (p : Matrix y z ℂ) (a : ℤ) : Prop where
  high (j) : a < X.deg j
  low (j) : Y.deg j = a
  sub : X.toSys.IsHom M i
  top : M.IsHom Y.toSys p
  ses : SES i p
  full : M.Exhausts id

namespace Case

variable (h : Case X Y M i p a)
include h

/-- On each possibly low-degree eigenspace, projection is injective. -/
theorem low_zero {g : ℤ × ℤ} (l : -a ≤ g.1) {v} (w : v ∈ M.hodgePiece id g)
    (k : p *ᵥ v = 0) : v = 0 := by
  obtain ⟨u, rfl⟩ := (h.ses.exact _).mp k
  have m : u ∈ X.toSys.hodgePiece id g := by
    refine mem_hodgePiece.mpr fun t => h.ses.mono ?_
    rw [mulVec_smul, mulVec_mulVec, h.sub.comm, ← mulVec_mulVec]
    exact mem_hodgePiece.mp w t
  by_cases nz : u = 0
  · rw [nz, mulVec_zero]
  obtain ⟨j, rfl⟩ := hasDegree m nz
  exact (not_le_of_gt (h.high j) (neg_le_neg_iff.mp l)).elim

theorem holds {g : ℤ × ℤ} {v} (w : v ∈ M.hodgePiece id g) (n : p *ᵥ v ≠ 0) :
    g = (-a, -a) := by
  obtain ⟨j, rfl⟩ := hasDegree ((h.top.map_hodgePiece_le id g) ⟨v, w, rfl⟩) n
  rw [h.low]

theorem piece : M.F id (-a) = M.hodgePiece id (-a, -a) := by
  refine le_antisymm (iSup₂_le fun g l v w => ?_) (M.hodgePiece_le_F id _)
  by_cases n : p *ᵥ v = 0
  · rw [h.low_zero l w n]
    exact zero_mem _
  rwa [← h.holds w n]

theorem onto (v) : ∃ u ∈ M.F id (-a), p *ᵥ u = v := by
  obtain ⟨w, rfl⟩ := h.ses.epi v
  induction w using Groups.Exhausts.induction h.full with
  | mem g w e =>
    by_cases n : p *ᵥ w = 0
    · exact ⟨0, zero_mem _, by rw [n, mulVec_zero]⟩
    rw [h.piece, ← h.holds e n]
    exact ⟨w, e, rfl⟩
  | add u v hu hv =>
    obtain ⟨l, t, r⟩ := hu
    obtain ⟨m, t', r'⟩ := hv
    exact ⟨l+m, add_mem t t', by rw [mulVec_add, r, r', mulVec_add]⟩

theorem onto_dR (v) :
    ∃ u ∈ M.FdR id (-a), M.dR Y.toSys p *ᵥ u = v := by
  obtain ⟨w, rfl⟩ := msurj_gl Y.toSys.P v
  obtain ⟨u, t, rfl⟩ := h.onto w
  exact ⟨M.P.val *ᵥ u, ⟨u, t, rfl⟩, by rw [mulVec_mulVec, dR_comm, mulVec_mulVec]⟩

theorem zero_dR {u} (m : u ∈ M.FdR id (-a)) (k : M.dR Y.toSys p *ᵥ u = 0) : u = 0 := by
  obtain ⟨v, t, rfl⟩ := m
  rw [mulVecLin_apply, mulVec_mulVec, dR_comm, ← mulVec_mulVec] at k
  rw [h.piece] at t
  have : p *ᵥ v = 0 := minj_gl Y.toSys.P (by rw [k, mulVec_zero])
  rw [h.low_zero le_rfl t this, map_zero]

end Case

/-- Canonical de Rham section of p. -/
structure Fit (Y : TMatrix y) (M : HSys z) (p : Matrix y z ℂ) (a : ℤ)
    (d : Matrix z y ℂ) : Prop where
  cancel : M.dR Y.toSys p * d = 1
  mem (j) : d.col j ∈ M.FdR id (-a)

namespace Case

variable (h : Case X Y M i p a)
include h

theorem exists_fit : ∃ d, Fit Y M p a d := by
  choose u m k using fun j => h.onto_dR ((1 : Matrix y y ℂ).col j)
  exact ⟨of (fun l j => u j l), Matrix.ext (fun l j => congrFun (k j) l), m⟩

theorem unique {d e} (w : Fit Y M p a d) (v : Fit Y M p a e) : d = e := by
  ext l j
  refine congrFun (sub_eq_zero.mp (h.zero_dR (sub_mem (w.mem j) (v.mem j)) ?_)) l
  rw [mulVec_sub, sub_eq_zero]
  exact congrArg (fun b => Matrix.col b j) (w.cancel.trans v.cancel.symm)

theorem fits_act {d} (w : Fit Y M p a d) (t) : act M t * d = d * act Y.toSys t := by
  rw [diag]
  ext l j
  rw [mul_diagonal, h.low, mul_comm (d l j)]
  change (act M t *ᵥ d.col j) l = (hodgeChar (-a, -a) t • d.col j) l
  obtain ⟨v, m, e⟩ := w.mem j
  rw [h.piece] at m
  rw [← e, mulVecLin_apply, act_vec M t m]

/-- Reconstruct the extension matrix, given sections on both sides. -/
theorem reconstruct {d} (w : Fit Y M p a d) (r : IsRationalPoint qbar d)
    {b : Matrix z y ℂ} (s : p*b = 1) (q : IsRationalPoint ℚ b) :
    ∃ G : TMatrix (x ⊕ y), G.deg = Sum.elim X.deg Y.deg ∧
      G.toSys.IsHom M (fromCols i b) ∧
      G.toSys.dR M (fromCols i b) = fromCols (X.toSys.dR M i) d := by
  have e : (M.P.val*b - d*Y.toSys.P.val).mulVecLin.range ≤
      (X.toSys.dR M i).mulVecLin.range := by
    rw [←(h.ses.dR X.toSys M Y.toSys).ker, mat_range_le_ker,
      Matrix.mul_sub, ← Matrix.mul_assoc, dR_comm, Matrix.mul_assoc, s, Matrix.mul_one,
      ← Matrix.mul_assoc, w.cancel, Matrix.one_mul, sub_self]
  obtain ⟨c, hc⟩ := mat_range_lift e
  let G := TMatrix.ofMatrix (Sum.elim X.deg Y.deg)
    (fromBlocks X.P.val c 0 Y.P.val) (by
      rintro (l|l) (j|j) m
      · simpa using X.triangular l j m
      · exact (not_lt_of_ge m ((h.low j).trans_lt (h.high l))).elim
      · simp
      · simpa using Y.triangular l j m)
  have eq : G.toSys.dR M (fromCols i b) = fromCols (X.toSys.dR M i) d := by
    rw [dR_eq_iff, mul_fromCols]
    change fromCols (X.toSys.dR M i) d * fromBlocks X.toSys.P.val c 0 Y.toSys.P.val = _
    rw [fromCols_mul_fromBlocks, dR_comm, hc, sub_add_cancel, Matrix.mul_zero, add_zero]
  refine ⟨G, rfl, ⟨h.sub.rat.fromCols q, eq.symm ▸ h.sub.rat_dR.fromCols r, fun t => ?_⟩, eq⟩
  have block : act G.toSys t = fromBlocks (act X.toSys t) 0 0 (act Y.toSys t) := by
    rw [diag, diag, diag]
    have hG : G.deg = Sum.elim X.deg Y.deg := rfl
    apply Matrix.ext
    rintro (l|l) (j|j) <;> simp [diagonal_apply, hG]
  rw [act_dR, eq, block, fromCols_mul_fromBlocks, mul_fromCols,
    (act_dR ..).mp (h.sub.comm t), h.fits_act w,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add]

end Case
end Align

namespace Glyph

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Align an extension with strictly separated degrees.
The top quotient has a single degree, possibly with multiplicity. -/
theorem extension (X Y : Glyph k) {M : Folio k}
    {i : X.obj ⟶ M} {p : M ⟶ Y.obj} (short : Short i p)
    (fresh : M.Fresh)
    (a : ℤ) (high : ∀ j, a < X.deg j) (low : ∀ j, Y.deg j = a) :
    ∃ G : Glyph k, Nonempty (G.obj ≅ M) ∧ ∀j, a ≤ G.deg j := by
  have h (s) : Align.Case (X.tm s) (Y.tm s) (M.sys s) (i.b s) (p.b s) a :=
    ⟨by rw [X.agrees]; exact high, by rw [Y.agrees]; exact low,
      i.ok.mor s, p.ok.mor s, short s, fresh.ex s⟩
  choose d fit using fun s => (h s).exists_fit
  have compat {s t σ} (o : Over s t σ) : twist σ (d s) = d t := by
    refine (h t).unique ⟨?_, fun j => ?_⟩ (fit t)
    · change p.d t * twist σ (d s) = _
      have k : p.d s * d s = 1 := (fit s).cancel
      rw [Map.d, ← p.ok.compat o, ← twist_matrix_mul, k, twist_one]
    · rw [← fresh.f o]
      exact (twist_mem_twistSub σ _).mpr ((fit s).mem j)
  have r s : IsRationalPoint qbar (d s) := fun _ o => compat (over_fix o)
  choose b q sec using fun s => (p.ok.mor s).rat.exists_rightInverse (short s).epi
  choose T deg mor eqd using fun s => (h s).reconstruct (fit s) (r s) (sec s) (q s)
  let G : Glyph k := ⟨.of _, Sum.elim X.deg Y.deg, T,
    fun s => by rw [deg, X.agrees, Y.agrees]⟩
  have ok : G.obj.Admissible M (fun s => fromCols (i.b s) (b s)) := by
    refine ⟨mor, fun {s t σ} o => ?_⟩
    change twist σ ((T s).toSys.dR (M.sys s) (fromCols (i.b s) (b s))) =
      (T t).toSys.dR (M.sys t) (fromCols (i.b t) (b t))
    have ic : twist σ ((X.tm s).toSys.dR (M.sys s) (i.b s)) =
        (X.tm t).toSys.dR (M.sys t) (i.b t) := i.ok.compat o
    rw [eqd, eqd, twist_fromCols, ic, compat o]
  let f : G.obj ⟶ M := ⟨_, ok⟩
  have : IsIso f := (isIso_iff _).mpr fun s => (short s).cols (sec s)
  refine ⟨G, ⟨asIso f⟩, ?_⟩
  rintro (j|j)
  · exact (high j).le
  · exact (low j).ge

variable {X Y : Glyph k}

section
omit [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem rat (f : X.obj ⟶ Y.obj) (s) : IsRationalPoint ℚ (f.d s) :=
  TMatrix.rat_dR_of_isHom (f.ok.mor s)

theorem graded (f : X.obj ⟶ Y.obj) (s) : ShiftHomog Y.deg X.deg 0 (f.d s) := by
  rw [← X.agrees s, ← Y.agrees s]
  exact (TMatrix.isHom_iff.mp (f.ok.mor s)).2

end

theorem constant (f : X.obj ⟶ Y.obj) (s t) : f.d s = f.d t := by
  obtain ⟨σ, o⟩ := exists_over s t
  exact (rat f s σ (.rat σ)).symm.trans (f.ok.compat o)

/-- Hodge-slot morphisms extend to global ones under absoluteness.
Key: rational graded de Rham matrices. -/
theorem lift (h : Absolute X.obj Y.obj)
    {s f} (m : (X.obj.sys s).IsHom (Y.obj.sys s) f) :
    ∃ g : X.obj ⟶ Y.obj, g.b s = f := by
  let d := (X.obj.sys s).dR (Y.obj.sys s) f
  have r : IsRationalPoint ℚ d := TMatrix.rat_dR_of_isHom m
  have e (t) : ∃ g, (X.obj.sys t).IsHom (Y.obj.sys t) g ∧
      (X.obj.sys t).dR (Y.obj.sys t) g = d := by
    obtain ⟨σ, o⟩ := exists_over s t
    obtain ⟨g, n, c⟩ := h o m
    exact ⟨g, n, c.symm.trans (r σ (.rat σ))⟩
  choose g n c using e
  exact ⟨⟨g, n, fun {_ _ σ} _ => by rw [c, c]; exact r σ (.rat σ)⟩,
    (X.obj.sys s).dR_injective _ (c _)⟩

end Glyph

end OAI.NumberTheory.Transcendence.MixedTate.MT

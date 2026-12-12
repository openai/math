module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTaylor
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLow

/-!
# Normalize the cusp residue

For a ribbon with nonpositive integral spectrum, iterative modification
at zero leads to a nilpotent residue. It preserves the other conditions,
notably Taylor conditions on readers and writers.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

namespace Ribbon

variable {B : L.Base} {n F I : Type}
  [Fintype n] [DecidableEq n] [Fintype F] [DecidableEq F] [Fintype I]

abbrev Hosted (R : Ribbon B n F I) : Prop :=
  ∃ D f, R.Hosts D f

lemma Hosted.pre {m : Type} [Fintype m] [DecidableEq m]
    {S : Ribbon B m F I} {R : Ribbon B n F I}
    {s : Strand B (F ⊕ m) (F ⊕ n)} (h : R.Hosted) (hs : s.Connects S.E R.E)
    (split : s.Split) (hr : ∀ i, S.read i = R.read i ᵥ* s.b) :
    S.Hosted := by
  obtain ⟨D,f,hf⟩ := h
  exact ⟨D, fun i => (f i).comp s, hf.ok, fun i => (hf.embed i).comp hs,
    hf.split.comp split, fun i => by rw [hr, hf.reader, vecMul_vecMul]; rfl⟩

def gauge (R : Ribbon B n F I) (T : GL (F ⊕ n) B.line.R)
    (M : Matrix (F ⊕ n) (F ⊕ n) ℚ[X]) : Ribbon B n F I :=
  ⟨R.toFront,(R.E.gauge T).P,M⟩

variable {Ω : GL n ℂ} {R : Ribbon B n F I}
  {T : GL (F ⊕ n) B.line.R} {M : Matrix (F ⊕ n) (F ⊕ n) ℚ[X]}

lemma Hosted.gauge (h : R.Hosted) : (R.gauge T M).Hosted := by
  refine h.pre (s := ⟨1,T⁻¹.val⟩) (fun r => ?_) (Strand.split_gauge _) (fun i => ?_)
  · rw [cast_one, Matrix.mul_one]
    exact (gl_inv_mul_eq (g := GeneralLinearGroup.map r.evR T)).mpr rfl |>.symm
  · exact (vecMul_one _).symm

section
omit [Fintype I]

lemma gauge_period (r) :
    ((R.gauge T M).P r).val = T.val.map r.evR * (R.P r).val := rfl

lemma gauge_reader (i r) :
    (R.gauge T M).reader i r = R.reader i r ᵥ* T⁻¹.val.map r.evR := by
  rw [Ribbon.reader, Ribbon.reader, vecMul_vecMul]
  change R.readC i ᵥ* (GeneralLinearGroup.map r.evR T * R.P r)⁻¹.val = _
  rw [_root_.mul_inv_rev]
  rfl

lemma gauge_writer (i r) :
    (R.gauge T M).writer i r = T.val.map r.evR *ᵥ R.writer i r := by
  rw [Ribbon.writer, gauge_period, ← mulVec_mulVec]; rfl

lemma Shape.modify (h : R.Shape Ω)
    {E : Matrix (F ⊕ n) (F ⊕ n) ℚ} {μ : ℚ} (ne : μ ≠ 0)
    (he : E * cuspRes R.N = μ • E)
    (hs : matSnd F n ℚ * E = 0)
    (hor : Horizontal (finiteConn B R.N) (finiteConn B M) T.val)
    (ht : ∀ r : Route B, T.val.map r.evR = tailor (E.map qc) r.z⁻¹)
    (hi : ∀ r : Route B, T⁻¹.val.map r.evR = tailor (E.map qc) r.z) :
    (R.gauge T M).Shape Ω := by
  refine ⟨h.travels.gauge _, h.runs.gauge hor, quotient_iff.mpr fun r => ?_, h.spans,
    fun i => ?_, fun i => ?_⟩
  · have s := congrArg (fun A => A.map qc) hs
    rw [Matrix.map_mul, map_matSnd, cast_zero] at s
    rw [gauge_period, ← Matrix.mul_assoc, ht, tailor, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, s, smul_zero, add_zero, sub_zero]
    exact h.snd _
  · obtain ⟨_,k⟩ := h.reader i
    refine ⟨_, ((k.vecMul (1-E)).add (k.vecMul E).X_mul).congr (fun r => ?_)⟩
    rw [Matrix.map_sub _ (map_sub _), cast_one, gauge_reader, hi,
      tailor, vecMul_add, vecMul_smul]
  obtain ⟨s,k⟩ := h.writer i
  have hz : initial (E.map PowerSeries.C *ᵥ s) = 0 := by
    have t := k.residue (h.sections.writer i)
    have e := congrArg (fun A => A.map qc) he
    rw [Matrix.map_mul, cast_smul] at e
    rw [Taylor.initial_mulVec]
    apply smul_right_injective _ (show qc μ ≠ 0 by rwa [Ne, map_eq_zero])
    dsimp only
    rw [← smul_mulVec, ← e, ← mulVec_mulVec, show _ = _ from t, mulVec_zero, smul_zero]
  obtain ⟨_,d⟩ := (k.mulVec E).divide hz
  refine ⟨_, ((k.mulVec (1-E)).add d).congr (fun r => ?_)⟩
  rw [Matrix.map_sub _ (map_sub _), cast_one, gauge_writer, ht,
    tailor, add_mulVec, smul_mulVec]

end

/-- Normalize without changing front. -/
theorem Shape.normalize (h : R.Shape Ω) (u : R.Hosted)
    (low : Low (cuspRes R.N)) :
    ∃ S : Ribbon B n F I, S.Ready Ω ∧ S.toFront = R.toFront := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-(cuspRes R.N).trace)
  induction k generalizing R with
  | zero =>
    rw [Nat.cast_zero] at hk
    exact (not_lt_of_ge (neg_nonneg.mpr low.trace) hk).elim
  | succ k ih =>
    by_cases hn : IsNilpotent (cuspRes R.N)
    · exact ⟨R,⟨h,hn,u⟩,rfl⟩
    obtain ⟨a,E,hid,ht,he,hs⟩ := low.projector hn h.last_res
    obtain ⟨M,T,hor,t,i,f,g⟩ := modification B hid he
    rw [sub_add_cancel] at g
    obtain ⟨low',tr⟩ := low.shift ht he f g
    have ne : -(a : ℚ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) a]
    refine ih (R := R.gauge T M) (h.modify ne he hs hor t i) u.gauge low' ?_
    rw [Nat.cast_succ] at hk
    change - (cuspRes M).trace < _
    rw [tr]
    linarith only [hk]

end Ribbon
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

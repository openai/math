module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMany
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSaturation

/-!
# Descent of regularity

Given a split injection of journeys, move the target period into a
gauge regular at infinity. Over ℚ[1/z], saturate: one can choose a
gauge on source so the matrix of inclusion is defined and split there.
Projecting, one finds a logarithmic system on source in this gauge.
-/

noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH Groups

variable {B : L.Base} {m n : Type}

/-! ## Inverse-coordinate PID -/

def invPoly (B : L.Base) : ℚ[X] →+* B.line.R :=
  eval₂RingHom (algebraMap _ _) (B.t_unit.unit⁻¹).val

lemma ev_invPoly (r : Route B) (p : ℚ[X]) :
    r.evR (invPoly B p) = evQ r.z⁻¹ p := by
  refine DFunLike.congr_fun (show r.evR.comp (invPoly B) = _ from
    Polynomial.ringHom_ext' (Subsingleton.elim ..) ?_) p
  rw [RingHom.comp_apply, invPoly, coe_eval₂RingHom, eval₂_X, evQ_X]
  apply eq_inv_of_mul_eq_one_left
  rw [← r.evR_t, ← map_mul, B.t_unit.val_inv_mul, map_one]

lemma inj_invPoly (B : L.Base) : Function.Injective (invPoly B) := by
  refine (injective_iff_map_eq_zero _).mpr (fun p hp => ?_)
  by_contra he
  obtain ⟨z,hz,hn⟩ := ((cofinite_plane B).and
    (inv_injective.tendsto_cofinite.eventually (cofinite_evQ_ne he))).exists
  let r : Route B := ⟨⟨_,hz⟩,direct _ _⟩
  apply hn
  change evQ r.z⁻¹ p = 0
  rw [← ev_invPoly, hp, map_zero]

lemma reverse_eval (p : ℚ[X]) (N : ℕ) (hp : p.natDegree ≤ N) :
    invPoly B (X ^ (N-p.natDegree) * p.reverse) =
      (B.t_unit.unit⁻¹).val ^ N * algebraMap ℚ[X] B.line.R p := by
  let : Invertible B.line.t := ⟨_, B.t_unit.unit.inv_mul, B.t_unit.unit.mul_inv⟩
  have h : invPoly B p.reverse * B.line.t ^ p.natDegree =
      algebraMap ℚ[X] B.line.R p :=
    (eval₂_reverse_mul_pow (algebraMap _ _) B.line.t p).trans
      (DFunLike.congr_fun (f := eval₂RingHom _ B.line.t)
        (Polynomial.ringHom_ext' (Subsingleton.elim ..) (eval₂_X ..)) p)
  have e : (B.t_unit.unit⁻¹).val ^ N =
      invPoly B X ^ (N-p.natDegree) * (B.t_unit.unit⁻¹).val ^ p.natDegree := by
    rw [invPoly, coe_eval₂RingHom, eval₂_X, ← pow_add, Nat.sub_add_cancel hp]
  rw [map_mul, map_pow, e, mul_assoc, ← h,
    mul_left_comm ((B.t_unit.unit⁻¹).val ^ _), ← mul_pow,
    B.t_unit.val_inv_mul, one_pow, mul_one]

variable [Fintype m] [Fintype n]

lemma den (A : Matrix n m B.line.R) :
    ∃ d : B.line.Rˣ, ∃ P : Matrix n m ℚ[X], P.map (invPoly B) = d.val • A := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers B.line.d) (fun x : n × m => A x.1 x.2)
  choose p hp using hb
  let N := Finset.univ.sup (fun x => (p x).natDegree)
  refine ⟨(B.t_unit.unit⁻¹)^N * (IsLocalization.map_units B.line.R b).unit,
    of (fun i j => X ^ (N - (p (i,j)).natDegree) * (p (i,j)).reverse),
    Matrix.ext (fun i j => ?_)⟩
  rw [Matrix.map_apply, of_apply,
    reverse_eval _ N (Finset.le_sup (f := fun x => (p x).natDegree) (Finset.mem_univ _)),
    hp, Algebra.smul_def, ← mul_assoc]
  rfl

variable [DecidableEq m] [DecidableEq n]
    {J : Journey B m} {K : Journey B n}
    {Y : Potential B m} {Z : Potential B n}

/-- If a relation of periods gives split inclusion into a system Z,
project along a differentiable retraction to get a system Y. -/
public theorem runs_descend
    (D : Matrix n m ℂ) (U : Route B → Matrix n m ℂ)
    (e : ∀ r, (K.P r).val * D = U r * (J.P r).val)
    {L L' : Route B → Matrix m n ℂ}
    (hl : HasD L L') (split : ∀ r, L r * U r = 1)
    (k : K.Runs Z) (hy : ∀ r, Y r = (L r * Z r - L' r) * U r) :
    J.Runs Y := by
  refine (hl.rect (k.hasD.rect_right D)).replace (fun r => ?_) (fun r => ?_)
  · rw [e, ← Matrix.mul_assoc, split, Matrix.one_mul]
  · rw [Matrix.neg_mul, Matrix.mul_assoc, e, Matrix.mul_neg,
      hy, Matrix.mul_assoc, Matrix.sub_mul, neg_sub, Matrix.mul_assoc, sub_eq_add_neg]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma hasD_invPoly (L : Matrix m n ℚ[X]) :
    HasD (B := B) (fun r => L.map (evQ r.z⁻¹))
      (fun r => (-(r.z⁻¹ ^ 2)) • (L.map derivative).map (evQ r.z⁻¹)) := by
  refine HasD.matrix.mpr fun i j r => ?_
  have h := ((L i j).hasDerivAt_aeval r.z⁻¹).scomp _ (hasDerivAt_inv r.z_ne)
  rw [← inv_pow] at h
  exact h.congr_of_eventuallyEq (r.eventually_z_near.mono fun z hz =>
    congrArg (fun z => evQ z⁻¹ (L i j)) hz)

lemma reciprocal_sub {q} (hq : InvDenom B q) {M} (k : K.Runs (reciprocal B q M))
    (D : Matrix n m ℂ) (U : Matrix n m ℚ[X]) (L : Matrix m n ℚ[X]) (h : L * U = 1)
    (e : ∀ r, (K.P r).val * D = U.map (evQ r.z⁻¹) * (J.P r).val) :
    ∃ M', J.Runs (reciprocal B q M') := by
  -- (LN - d L')U
  refine ⟨(L * M - (X * q) • (L.map derivative)) * U,
    runs_descend _ _ e (hasD_invPoly L) (fun r => ?_) k (fun r => ?_)⟩
  · rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  · have hn : evQ r.z⁻¹ (X * q) ≠ 0 := by
      rw [map_mul, evQ_X]
      exact mul_ne_zero (inv_ne_zero r.z_ne) (hq.nonzero r.x)
    have es : ((X * q) • L.map derivative).map (evQ r.z⁻¹) =
        evQ r.z⁻¹ (X * q) • (L.map derivative).map (evQ r.z⁻¹) :=
      Matrix.ext fun _ _ => map_mul (evQ r.z⁻¹) _ _
    rw [reciprocal, reciprocal, conn, conn, Matrix.map_mul, ← Matrix.smul_mul,
      ← Matrix.smul_mul, Matrix.map_sub, smul_sub, smul_sub, es,
      inv_smul_smul₀ hn, Matrix.map_mul, Matrix.mul_smul, Matrix.mul_smul]
    exact map_sub _

lemma regular_via_reciprocal {q} (hq : InvDenom B q) {M}
    (j : J.Runs Y) (k : K.Runs (reciprocal B q M))
    {f : Strand B m n} (hf : f.Connects J K) (hs : f.Split) :
    Regular Y := by
  obtain ⟨g,-,hg⟩ := hs
  obtain ⟨Q,U,L,split,e⟩ := splitOverPID _ (inj_invPoly B) f.d ⟨_,hg⟩ (den _)
  have he : f.d = U.map (invPoly B) * Q⁻¹.val := gl_mul_inv_eq.mpr e.symm |>.symm
  obtain ⟨M',h⟩ := reciprocal_sub (J := J.gauge Q⁻¹) hq k
    (f.b.map (algebraMap ℤ ℂ)) U L split (fun r => by
      have ee : (U.map (invPoly B)).map r.evR = U.map (evQ r.z⁻¹) :=
        Matrix.ext fun _ _ => ev_invPoly r _
      rw [hf, he, Matrix.map_mul, ee, Matrix.mul_assoc]
      rfl)
  exact ⟨q,hq,M',Q⁻¹,(Journey.gauge_connects Q⁻¹).horizontal j h⟩

public theorem Regular.sub (hr : Regular Z)
    (j : J.Runs Y) (k : K.Runs Z) {f : Strand B m n}
    (hf : f.Connects J K) (hs : f.Split) : Regular Y := by
  obtain ⟨q,hq,M,T,t⟩ := hr
  exact regular_via_reciprocal hq j (k.gauge t) ((Journey.gauge_connects T).comp hf)
    ((Strand.split_gauge T).comp hs)

public theorem regular_many {I : Type} [Fintype I] {d : I → Type}
    [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
    {K : ∀ i, Journey B (d i)} {Z : ∀ i, Potential B (d i)}
    (j : J.Runs Y) (k : ∀ i, (K i).Runs (Z i)) (hr : ∀ i, Regular (Z i))
    {f : ∀ i, Strand B m (d i)}
    (hf : ∀ i, (f i).Connects J (K i)) (hs : SplitMany f) :
    Regular Y := by
  classical
  exact (Journey.regular_diag hr).sub j (Journey.runs_iSum k)
    (Journey.connects_iSum hf) hs.split

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

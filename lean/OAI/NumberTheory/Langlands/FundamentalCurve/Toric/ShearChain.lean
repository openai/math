module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Rake.ShearInput
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Coupler

/-!
# Iterating the two-variable shear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {B : Base} {G : Type} [Finite G] {H : Axes B.R} {S : SectorRay B G}

structure Rack (H : Axes B.R) (S : SectorRay B G) where
  rake : Rake H S
  w : ℝ
  A : ℝ
  m : ℕ
  wp : 0 < w
  mp : 0 < m
  ap : m*w < A

namespace Rack
variable (r : Rack H S)

lemma pos : 0 < r.A := (mul_pos (Nat.cast_pos.mpr r.mp) r.wp).trans r.ap

abbrev X (b : ℝ) : Reg B.R :=
  ⟨_, r.rake.neutral r.pos b, r.pos.trans_eq (r.rake.law r.pos).rank.symm⟩

abbrev Y (c : ℝ) : Reg B.R :=
  ⟨_, r.rake.neutral r.wp c, r.wp.trans_eq (r.rake.law r.wp).rank.symm⟩

abbrev start : Reg B.R :=
  ⟨_, (r.rake.law r.wp).neutral, r.wp.trans_eq (r.rake.law r.wp).rank.symm⟩

variable [NeutralTensor B.R] {n : ℕ}

abbrev stack (b : Fin n → ℝ) : Reg B.R :=
  ⟨colB (fun i => (r.X (b i)).b), by
    induction n with
    | zero => exact (1 : Reg B.R).alive
    | succ n ih => exact (r.X (b 0) ⊗ᵣ ⟨_, ih (Fin.tail b)⟩).alive⟩

lemma rank (b : Fin n → ℝ) : (r.stack b).b.rank = r.A^n := by
  induction n with
  | zero => rw [pow_zero]; exact B.R.rank_unit
  | succ n ih =>
    change (r.X (b 0) ⊗ᵣ r.stack (Fin.tail b)).b.rank = _
    rw [Reg.rank_tensor, ih, pow_succ', show (r.X (b 0)).b.rank = _ from (r.rake.law r.pos).rank]

abbrev box (b : Fin n → ℝ) (a : Fin n → DyadRoot) (h : ℝ) : (r.stack b).Cut :=
  colBox fun i => (H r.A).pkt (.ofDyad (a i)) h

lemma chain (e : Fin n → ℤ) (b : Fin n → ℝ) (he : ∀ i, |e i| ≤ 1)
    (c : ℝ) (hc : c = r.m * ∑ i, e i * b i) {h d : ℝ} (hp : 0 ≤ h) (dp : 0 ≤ d) :
    ∃ N : Reg B.R, N.b.rank = (r.A - r.m*r.w)^n ∧
      ∃ f : Coupler (r.stack b ⊗ᵣ r.start) (r.Y c ⊗ᵣ N),
      ∀ (a : Fin n → DyadRoot) (t : DyadRoot),
        f.aim (r.box b a h ⊗ₓ (H r.w).pkt (.ofDyad t) d) ≤
          ((H r.w).pkt (.ofDyad ((∏ i, a i ^ e i)^r.m * t)) (n*h+d)).tensor ⊤ := by
  induction n generalizing c with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hc
    subst c
    let g : Coupler r.start (r.Y 0) := ⟨_, r.rake.start r.wp, (Coupler.id r.start).epi⟩
    refine ⟨r.stack b, (r.rank b).trans (by simp), (Link.braid ..).wire.seq
      (g.tensor (Coupler.id _)), ?_⟩
    intro a t
    simp only [Coupler.aim_seq, Coupler.aim_wire, Link.turn_braid, Coupler.aim_tensor,
      Finset.univ_eq_empty, Finset.prod_empty, one_pow, one_mul, Nat.cast_zero, zero_mul, zero_add]
    exact Sb.tensor_mono (Mor.aid_push _).le le_top
  | succ n ih =>
    let c' := (r.m : ℝ) * ∑ i, (Fin.tail e i : ℝ) * Fin.tail b i
    obtain ⟨N,nr,f,fa⟩ := ih (Fin.tail e) (Fin.tail b) (fun i => he _) c' rfl
    rw [Fin.sum_univ_succ, mul_add] at hc
    change c = _ + c' at hc
    subst c
    obtain ⟨M,mr,g,I,E,mov⟩ := r.rake.step r.wp r.mp r.ap (he 0) (b 0) c'
    let k : Coupler (r.X (b 0) ⊗ᵣ r.Y c') (r.Y (r.m * (e 0 * b 0) + c') ⊗ᵣ M) := ⟨g,I,E⟩
    refine ⟨M ⊗ᵣ N, by rw [Reg.rank_tensor, nr, mr, pow_succ'],
      (Link.assoc (r.X (b 0)) (r.stack (Fin.tail b)) _).wire.seq
        (((Coupler.id _).tensor f).seq (k.pad N)), ?_⟩
    intro a t
    let u : (r.X (b 0)).Cut := (H r.A).pkt (.ofDyad (a 0)) h
    let v : r.start.Cut := (H r.w).pkt (.ofDyad t) d
    change (Coupler.seq _ _).aim ((u ⊗ₓ r.box (Fin.tail b) (Fin.tail a) h) ⊗ₓ v) ≤ _
    rw [Coupler.aim_seq, Coupler.aim_wire, Link.turn_assoc, Coupler.aim_seq,
      Coupler.aim_tensor, Coupler.aim_id]
    refine ((k.pad N).mono (Sb.tensor_mono le_rfl (fa (Fin.tail a) t))).trans ?_
    rw [Fin.prod_univ_succ, mul_pow, mul_assoc,
      show ((n+1 : ℕ):ℝ)*h+d = h + (n*h+d) by push_cast; ring]
    have m := mov (a 0) ((∏ i, Fin.tail a i ^ Fin.tail e i)^r.m * t)
      h (n*h+d) hp (by positivity)
    exact (k.aim_pad m ⊤).trans (Sb.tensor_mono le_rfl le_top)

end Rack

private lemma narrow {A x ε : ℝ} {d : ℕ} (ha : 0 < A) (hx : 0 < x) (hd : 1 ≤ d)
    (thin : d / A ≤ ε) (sm : x*ε < 1) :
    x < A ∧ (1-x*ε)*A^d ≤ (A-x)^d ∧ (A-x)^d ≤ A^d := by
  have xt : x*(d/A) < 1 := (mul_le_mul_of_nonneg_left thin hx.le).trans_lt sm
  rw [← mul_div_assoc, div_lt_one ha] at xt
  have lt : x < A := (le_mul_of_one_le_right hx.le (by exact_mod_cast hd)).trans_lt xt
  refine ⟨lt, ?_, pow_le_pow_left₀ (by linarith) (by linarith) _⟩
  rw [← le_div_iff₀ (pow_pos ha d), ← div_pow, sub_div, div_self ha.ne', sub_eq_add_neg 1 (x/A)]
  refine le_trans ?_ (one_add_mul_le_pow ?_ d)
  · rw [show (d:ℝ) * -(x/A) = -(x*(d/A)) by ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left thin hx.le) _
  · linarith [(div_lt_one ha).mpr lt]

theorem Rake.shears [NeutralTensor B.R] (ok : Rake H S) : Shears H S := by
  intro s m ε w d e b mp wp dp _ era sm sign c z g
  have ap : 0 < (s.A : ℝ) := by linarith only [era.A]
  obtain ⟨lt,lo,up⟩ := narrow ap (mul_pos (Nat.cast_pos.mpr mp) wp) era.d era.thin sm
  let r : Rack H S := ⟨ok,w,s.A,m,wp,mp,lt⟩
  let h := (s.A : ℝ) / 2^s.k
  obtain ⟨N,nr,f,fa⟩ := r.chain e b sign.1 c rfl (h := h) (by unfold h; positivity) dp.le
  refine ⟨N, ?_, ?_, _, f.int, f.epi, fun a => ?_⟩
  · rw [nr, show z.rank = _ from r.rank b]
    exact lo
  · rw [nr, show z.rank = _ from r.rank b]
    exact up
  have j : (key e a).val = ∏ i, (a i).val ^ e i := by
    change (Grid s).subtype _ = _
    simp only [key, map_prod, map_zpow]
    rfl
  have signal := fa (fun i => (a i).val) ((key e a).val⁻¹ ^ r.m)
  rw [← j, ← mul_pow, mul_inv_cancel, one_pow] at signal
  apply signal.trans
  exact Sb.tensor_mono ((ok.law wp).mono _
    ((add_comm _ _).trans_le (add_le_add le_rfl era.fine))) le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

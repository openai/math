module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FWordBounds
public import OAI.NumberTheory.Transcendence.Exponential.RR.FPorts
import OAI.NumberTheory.Transcendence.Curves.Taylor.Change

/-!
# Port size and the regime of estimates

In our estimates we use:

* overhead `B`, typically `R D r ^ N` for fixed but large N;
* input bound `h`, much smaller than precision P.

We arrange `h ≥ B`. This means widening the input bound from the
theorem a little; we will take the δ there small enough depending
on N.

This file supplies the arithmetic entry bounds.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open PowerSeries

/-- Regime of estimates. -/
structure Regime (k α : Type) [Field k] [NumberField k] [Fintype α] (B h P : ℝ) : Prop where
  degree : (Module.finrank ℚ k : ℝ) ≤ h
  alphabet : 1 + (Fintype.card α : ℝ) ≤ h
  lower : 100 ≤ B
  upper : B ≤ h
  precision : h^4 ≤ Real.sqrt (√P)

variable {k α : Type} [Field k] [Fintype α] {B h P : ℝ}

namespace Regime
variable [NumberField k] (e : Regime k α B h P)
include e

lemma B1 : 1 ≤ B := le_trans (by norm_num) e.lower
lemma B0 : 0 ≤ B := le_trans (by norm_num) e.lower
lemma large : 100 ≤ h := e.lower.trans e.upper
lemma one : 1 ≤ h := e.B1.trans e.upper
lemma nonneg : 0 ≤ h := e.B0.trans e.upper

lemma sqrt_precision : h^4 ≤ √P :=
  le_trans (le_self_pow₀ (one_le_pow₀ e.one) (by decide : (2:ℕ) ≠ 0))
    ((Real.le_sqrt (by positivity) (by positivity)).mp e.precision)

lemma fourth : h^4 ≤ P := by
  have hP : 0 ≤ P := (Real.sqrt_pos.mp
    (lt_of_lt_of_le (by have := e.one; positivity) e.sqrt_precision)).le
  exact le_trans (le_self_pow₀ (one_le_pow₀ e.one) (by decide : (2:ℕ) ≠ 0))
    ((Real.le_sqrt (by positivity) hP).mp e.sqrt_precision)

lemma ample : h ≤ P := (le_self_pow₀ e.one (by decide : (4:ℕ) ≠ 0)).trans e.fourth
lemma P1 : 1 ≤ P := e.one.trans e.ample
lemma P0 : 0 ≤ P := e.nonneg.trans e.ample

end Regime

variable [Algebra k qbar] {l : Line k} {A : Cover l}

/-- Fixed series bound. -/
def TaylorBound (ω : α → Ω[A⁄k]) (a : Point k A) (B : ℝ) : Prop :=
  ∃ f, CapFee f B ∧ ∀ (v : Emb qbar) i (n : ℕ),
    v.abv (coeff n (A.taylor (a.extend (algebraMap k qbar)) (A.ω.symm (ω i)))) ≤
      exp (((n:ℝ)+1) * f v)

section
open Cover
variable [WindowKit]

/-- Local form of the JetHeight estimate, with a single bill. -/
private lemma series_budget {L : Line qbar} {Y : Cover L} (p : Point qbar Y) (x : Y) :
    ∃ f C, Emb.Budget f C ∧ ∀ (v : Emb qbar) (i : ℕ),
      v.abv (coeff i (Y.taylor p x)) ≤ exp (((i:ℝ)+1) * f v) := by
  obtain ⟨r,hx⟩ := exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
  obtain ⟨C,_,h⟩ := WindowKit.bound L (Y.z p) (regular_z p)
  obtain ⟨f,hf,_,h⟩ := h Y.deg.factorial
  specialize h (A := Y) (.inr rfl)
  let J := Y.jets (Y.z p) (n+1) (L.d ^ r • x)
  have b := Emb.budget_logsAff (Set.finite_range J)
  refine ⟨_, _, (hf.mul (by positivity : 0 ≤ 2*(n:ℝ)+r+3)).add b, fun v i => ?_⟩
  refine ((h v).series_le (h v) hn (v.abv_le_exp_logsAff (Set.finite_range J))
    ⟨p,rfl⟩ le_rfl).trans (Real.exp_le_exp.mpr ?_)
  have hfv := hf.nonneg v
  have := b.nonneg v
  rw [← sub_nonneg]
  unfold J at *
  ring_nf
  positivity

lemma eventual_taylor (ω : α → Ω[A⁄k]) (a : Point k A) :
    ∃ C, ∀ B, C ≤ B → TaylorBound ω a B := by
  let σ := algebraMap k qbar
  let e := A.change σ
  let p := (e.pt (.id _)).symm (a.extend σ)
  choose f c b h using fun i => series_budget p (e (A.ω.symm (ω i)))
  obtain ⟨C,hC⟩ := CapFee.of_budget (Emb.Budget.sum (s := Finset.univ) (fun i _ => b i))
  refine ⟨C, fun B hB => ⟨_, hC.mono hB, fun v i n => ?_⟩⟩
  rw [← e.taylor_pt_symm (ι' := .id _) (a.extend σ)]
  exact (h i v n).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => f j v) (fun j _ => (b j).nonneg v)
      (Finset.mem_univ i)) (by positivity)))

end

variable [NumberField k] {D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {ω : α → Ω[A⁄k]} {a : Point k A} {M : α → Matrix I I k} {r : ℕ}

omit [Algebra k qbar] in
lemma Regime.height (e : Regime k α B h P) (hr : r ≤ h) (hb : 1 + log r ≤ B) (n : ℕ) :
    (n : ℝ) + (((n : ℝ) + 1) * B +
        (n * B + log (denom n r) + r * (h^2 + 2*h))) ≤ (P + n) * B^2 := by
  have b := e.lower
  have bh := e.upper
  have h0 := e.nonneg
  calc
    _ ≤ (n : ℝ) + (((n : ℝ) + 1) * B +
        (n * B + 7 * n * B + h * (h^2 + 2*h))) := by
      have hd := (denom.log_bound n r).trans (mul_le_mul_of_nonneg_left hb (by positivity))
      gcongr
    _ = (B + h * (h^2 + 2*h)) + n * (1 + 9 * B) := by ring
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add (le_trans ?_ ((e.fourth).trans
        (le_mul_of_one_le_right e.P0 (one_le_pow₀ e.B1)))) (mul_le_mul_of_nonneg_left
        (by nlinarith) (by positivity))
      refine le_trans (add_le_add bh le_rfl) ?_
      obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le e.large
      rw [← sub_nonneg]; ring_nf; positivity

lemma frame_bill (e : Regime k α B h P) (t : Allowed D M r h) (ht : TaylorBound ω a B) (n : ℕ) :
    ∃ g, CapFee g ((n:ℝ)*B + log (denom n r) + r * (h^2 + 2*h)) ∧
    ∀ (v : Emb qbar) i j m, m ≤ n →
      v.abv (coeff m (t.stops.fore ω (a.extend (algebraMap k qbar)) i j)) ≤ exp (g v) ∧
      v.abv (coeff m (t.stops.back ω (a.extend (algebraMap k qbar)) i j)) ≤ exp (g v) := by
  obtain ⟨f,b,hb⟩ := ht
  obtain ⟨z,bz,hs⟩ := t.bill e.degree e.alphabet (algebraMap k qbar)
  have := e.nonneg
  refine ⟨_, ((b.mul (by positivity)).add (bill_toll (denom.pos ..))).add
    ((bz.add (.arch (by positivity))).mul (by positivity)), fun v i j m le => ?_⟩
  have hf := fees_sharp v
  have hh := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (b.budget.nonneg v))
    (hf.mono le (le_refl r))
  exact ⟨(t.stops.fore_bound (hs v) (hb v) hf m i j).trans
    (Real.exp_le_exp.mpr (add_le_add hh le_rfl)),
    (t.stops.back_bound (hs v) (hb v) hf m i j).trans
    (Real.exp_le_exp.mpr (add_le_add hh le_rfl))⟩

variable {T : Tower A} {x y : k}
  (i : D ≃ Sheet T.Y a) (w : K.Packet T.Z x y B)

omit [NumberField k] [Fintype D] [Nonempty D] in
private lemma slot_coeff_mul (ha : A.z a ∈ ({x, y} : Set k)) (n : ℕ) (v : Emb qbar)
    {d : ℝ} {g : qbar⟦X⟧} (hg : ∀ m, m ≤ n → v.abv (coeff m g) ≤ exp d)
    {f : w.I → T.Z} (p : D) (j : w.I) (hf : K.Controlled T.Z x y B w.cost (f j))
    (m : ℕ) (hm : m ≤ n) :
    v.abv (coeff m (slots i f p j * g)) ≤ exp (v.arch n + (((n : ℝ)+1)*w.cost v + d)) := by
  rw [coeff_mul]
  refine v.abv_sum_le_of_card ?_ (fun r hr => ?_)
  · refine le_trans ?_ (Real.add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast Nat.add_le_add_right hm 1
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
  refine v.abv_mul_le ((hf.jets v (A.z a) ha (T.atSheet (i p)) _).trans ?_)
    (hg _ (by omega))
  have := w.budget.nonneg v
  gcongr
  omega

variable {c : ℕ}

lemma light_port (e : Regime k α B h P) (t : Allowed D M r h) (ht : TaylorBound ω a B)
    (ha : A.z a ∈ ({x,y} : Set k)) (hr : 1 + log r ≤ B) (hc : B^2 ≤ R D r ^ c)
    (s : Set (Point k A)) (hs : a ∈ s) :
    S.Light (split T.Y s) P (R D r) c (port ω t.stops i w) := by
  have b : CapFee w.cost B := ⟨w.budget, w.bound⟩
  have := e.P0
  refine ⟨port_field_mem ω _ i w s hs, ?_, ?_⟩
  all_goals
    intro n
    obtain ⟨g,bg,hg⟩ := frame_bill e t ht n
    have bill := ((CapFee.arch (by positivity)).add ((b.mul (by positivity)).add bg)).mono
      ((e.height t.depth hr n).trans (mul_le_mul_of_nonneg_left hc (by positivity)))
    refine ⟨_, bill.budget, bill.cap, fun v p m hm => ?_⟩
  · exact slot_coeff_mul i w ha n v (fun d h => (hg v _ _ d h).2) _ _
      (f := w.f) (w.left _) m hm
  · exact slot_coeff_mul i w ha n v (fun d h => (hg v _ _ d h).1) _ _
      (f := w.g) (w.right _) m hm

omit [Fintype D] [Nonempty D] in
lemma prepared_port (e : Regime k α B h P) (t : Allowed D M r h)
    (ha : A.z a = x) (hc : B^2 ≤ R D r ^ c) :
    S.Prepared (split T.Y {a}) P (R D r) c (port ω t.stops i w).d := by
  subst x
  refine ⟨_, PowerSeries.mul_inv_cancel _ ?_, inv_port_mem ω t.stops i w _, fun n => ?_⟩
  · simp [port, w.normed]
  have cost : ((n:ℝ)+1) * B ≤ (P+n) * R D r ^ c :=
    mul_le_mul (by linarith [e.P1])
      ((le_self_pow₀ e.B1 (by decide : (2:ℕ) ≠ 0)).trans hc) e.B0
      (by have := e.P0; positivity)
  have b : CapFee w.cost B := ⟨w.budget,w.bound⟩
  have b' := (b.mul (by positivity)).mono cost
  exact ⟨_, b'.budget, b'.cap, fun v _ j hj =>
    (w.inverse v j).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 1)
        (w.budget.nonneg v)))⟩

omit [Fintype D] [Nonempty D] [Algebra k qbar] in
lemma width_main (e : Regime k α B h P) (t : Allowed D M r h) : S.Width (D × I) P :=
  t.dim'.trans (Real.exp_le_exp.mpr e.ample)

lemma width_port (e : Regime k α B h P) (t : Allowed D M r h) : S.Width (w.I × I) P := by
  rw [S.Width, Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]
  refine (mul_le_mul w.count t.dimI (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr (le_trans (add_le_add e.upper le_rfl) (le_trans ?_ e.fourth))
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le e.large
  rw [← sub_nonneg]; ring_nf; positivity

end OAI.NumberTheory.Transcendence.Exponential.RR.F

module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Product
public import OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget
import OAI.NumberTheory.Transcendence.Tensor.Dual.Packet
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Exponential.Braid.Channel

/-!
# Packet membership by sampling

To take advantage of the price estimates in the arithmetic tensor transfer,
we sample free parameters on a grid of roots of unity. There are no
size assumptions on the actual parameters (a key feature shared with P4).
We simply build some polynomials with good bounds on the grid and use
Zariski closure.

For the clean discount we must also include a possible low rank correction.
This is sampled in factored form. We sample actual clean products from their
templates (before deformations used for pricing), making height estimates
simple.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Shape MatrixApprox Arith Tensor Tensor.Dual

namespace Sample

/-- Polynomial ring. One free parameter per possible desired complex value. -/
abbrev Poly := MvPolynomial ℂ qbar

abbrev free : ℂ → Poly := MvPolynomial.X
abbrev coeff : qbar →+* Poly := MvPolynomial.C

abbrev embed : qbar →+* ℂ := qbar.val.toRingHom

/-- Actual specialization. -/
def actual : Poly →+* ℂ := MvPolynomial.eval₂Hom embed id

theorem actual_free (z : ℂ) : actual (free z) = z :=
  MvPolynomial.eval₂Hom_X' ..

theorem actual_coeff (z : qbar) : actual (coeff z) = z :=
  MvPolynomial.eval₂Hom_C ..

abbrev Grid (x : ℂ → qbar) := ∀ z, IsOfFinOrder (x z)
abbrev eval (x : ℂ → qbar) := MvPolynomial.eval x

theorem eval_coeff (x : ℂ → qbar) (z : qbar) : eval x (coeff z) = z :=
  MvPolynomial.eval_C ..

/-- Bound at an embedding of qbar after any grid specialization. -/
def Bound (v : Emb qbar) (p : Poly) (a : ℝ) :=
  ∀ ⦃x⦄, Grid x → v.abv (eval x p) ≤ Real.exp a

variable {v : Emb qbar} {p q : Poly} {a b : ℝ}

namespace Bound

theorem mono (h : Bound v p a) (e : a ≤ b) : Bound v p b :=
  fun _ hx => (h hx).trans (Real.exp_le_exp.mpr e)

theorem zero : Bound v 0 a := by
  intro x _
  rw [map_zero, map_zero]
  exact (Real.exp_pos _).le

theorem one : Bound v 1 0 := by
  intro x _
  simp

theorem mul (h : Bound v p a) (k : Bound v q b) : Bound v (p*q) (a+b) := by
  intro x hx
  rw [map_mul]
  exact v.abv_mul_le (h hx) (k hx)

theorem mul₀ (h : Bound v p 0) (k : Bound v q a) : Bound v (p*q) a :=
  (h.mul k).mono (zero_add _).le

theorem add (h : Bound v p a) (k : Bound v q a) :
    Bound v (p+q) (v.arch (Real.log 2) + a) := by
  intro x hx
  rw [map_add]
  exact v.abv_add_le (h hx) (k hx)

theorem sum {I : Type} [Fintype I] {p : I → Poly} (h : ∀ i, Bound v (p i) a) :
    Bound v (∑ i, p i) (v.arch (logCard I) + a) := by
  intro x hx
  rw [map_sum, logCard, Nat.card_eq_fintype_card]
  exact v.abv_sum_le (fun i _ => h i hx)

theorem matMul {I J K : Type} [Fintype J]
    {A : Matrix I J Poly} {B : Matrix J K Poly}
    (h : ∀ i j, Bound v (A i j) a) (k : ∀ j t, Bound v (B j t) b)
    (i : I) (t : K) :
    Bound v ((A * B) i t) (v.arch (logCard J) + (a+b)) :=
  sum (fun j => (h i j).mul (k j t))

theorem coeff {z : qbar} (h : v.abv z ≤ Real.exp a) : Bound v (coeff z) a := by
  intro x _
  rw [eval_coeff]
  exact h

theorem free (z : ℂ) : Bound v (free z) 0 := by
  intro x hx
  rw [show eval x (Sample.free z) = x z from MvPolynomial.eval_X .., Real.exp_zero,
    ← v.norm_hom]
  have h : IsOfFinOrder (v.hom (x z)) := v.hom.toMonoidHom.isOfFinOrder (hx z)
  exact h.norm_eq_one.le

end Bound

def archAt (σ : qbar →+* ℂ) : Emb qbar := ⟨none, σ⟩

theorem archAt_arch (σ : qbar →+* ℂ) (a : ℝ) : (archAt σ).arch a = a :=
  ite_eq_left rfl

theorem grid_free {x : ℂ → qbar} (hx : Grid x) (σ : qbar →+* ℂ) (z : ℂ) :
    ‖(σ.comp (eval x)) (free z)‖ ≤ Real.exp 0 :=
  Bound.free (v := archAt σ) z hx

theorem packet_of_poly {I : Type} {L : Layout Plane I} {price B : ℝ} (T : I → Poly)
    (ht : ∀ i v, Bound v (T i) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ : Poly →+* ℂ, TP L (σ ∘ T) price) :
    actual ∘ T ∈ packet L B price := by
  refine mem_packet_of_grid T ?_ id
  intro x hx
  refine ⟨?_, ?_, fun σ => hc (σ.comp _)⟩
  · intro i
    refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
    simpa only [Emb.arch, ite_eq_right hv, Real.exp_zero] using! ht i v hx
  · intro σ i
    rw [Real.rpow_def_of_pos (by norm_num)]
    simpa only [archAt_arch] using! ht i (archAt σ) hx

variable {P : Shape}

def sample (f : P.Frame ℂ) (G : P.Gate Poly) : P.Panel → Poly :=
  P.run (free ∘ f) G

theorem bound_sample (f : P.Frame ℂ) {G : P.Gate Poly}
    (h : ∀ w t o, Bound v (G w t o) a) (z : P.Panel) :
    Bound v (sample f G z) a := by
  rw [sample, run]
  split
  · exact (((Bound.free _).mul₀ (Bound.free _)).mul₀ (Bound.free _)).mul₀ (h ..)
  · exact Bound.zero

def spec (G : P.Gate Poly) (σ : Poly →+* ℂ) : P.Gate ℂ :=
  fun w => (G w).map σ

theorem spec_add (G H : P.Gate Poly) (σ : Poly →+* ℂ) :
    spec (G+H) σ = spec G σ + spec H σ := by
  funext w
  exact Matrix.ext (fun i j => map_add σ _ _)

theorem map_sample (f : P.Frame ℂ) (G : P.Gate Poly) (σ : Poly →+* ℂ) :
    σ ∘ sample f G = P.run (σ ∘ free ∘ f) (spec G σ) :=
  funext (P.run_map σ _ G)

theorem actual_sample (f : P.Frame ℂ) (G : P.Gate Poly) :
    actual ∘ sample f G = P.run f (spec G actual) := by
  rw [map_sample, show actual ∘ free ∘ f = f from funext (fun _ => actual_free _)]

theorem height_sample (f : P.Frame ℂ) {G : P.Gate Poly} {d : Emb qbar → ℝ} {H : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (d v)) (budget : Emb.Budget d H)
    {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f G) ≤ H :=
  budget.affineHeight_le (fun v z => bound_sample f (h v) z hx)

theorem packet_sample (f : P.Frame ℂ) {G : P.Gate Poly} {g : Scene} {B price : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ F, Bill (P.view g) (P.run F (spec G σ)) price) :
    P.run f (spec G actual) ∈ packet (P.layout g) B (price / Real.log 2) := by
  rw [← actual_sample]
  refine packet_of_poly _ (fun z v => bound_sample f (h v) z) ?_
  intro σ
  rw [map_sample]
  exact (hc σ _).tp

theorem actual_mat {I J : Type} (A : Matrix I J ℂ) :
    (A.map free).map actual = A :=
  Matrix.ext (fun _ _ => actual_free _)

/-- Lift pointwise low rank to polynomials, preserving the rank constraint. -/
theorem low {H : P.Gate ℂ} {r : ℝ} (h : ∀ w, LowRank r (H w)) :
    ∃ G : P.Gate Poly, spec G actual = H ∧
      (∀ σ w, LowRank r (spec G σ w)) ∧
      ∀ v w t o, Bound v (G w t o) (v.arch (logCard (Fin ⌊r⌋₊))) := by
  choose A B hmul using fun w => (h w).factor_fin
  refine ⟨fun w => (A w).map free * (B w).map free, ?_, ?_, ?_⟩
  · funext w
    rw [spec, Matrix.map_mul, actual_mat, actual_mat, hmul]
  · intro σ w
    rw [spec, Matrix.map_mul]
    refine (LowRank.mul ..).mono ?_
    rw [Fintype.card_fin]
    exact Nat.floor_le (h w).nonneg
  · intro v w t o
    exact (Bound.matMul (fun _ _ => Bound.free _) (fun _ _ => Bound.free _) t o).mono
      (by rw [add_zero, add_zero])

end Sample

open Sample

variable {P : Shape} {g : Scene} {s n : ℕ}

namespace Shape

/-- Generous rank-error budget. -/
def cut (P : Shape) (s : ℕ) := (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg

namespace Regime

variable (R : P.Regime g s n)

include R

/-! ## Crude packets -/

theorem packet_crude (f : P.Frame ℂ) (H : P.Gate ℂ) {B : ℝ} (hB : 0 ≤ B) :
    P.run f H ∈ packet (P.layout g) B ((P.aim g + 4000) / Real.log 2) := by
  let G : P.Gate Poly := fun w => (H w).map free
  have he : spec G actual = H := funext (fun _ => actual_mat _)
  rw [← he]
  exact packet_sample f (fun v _ _ _ => (Bound.free _).mono (v.arch_nonneg (by positivity)))
    (fun _ _ => R.crude ..)

/-! ## Discounted packets -/

variable {r : ℝ}

theorem fin_bound (hr : 0 ≤ r) (hc : r ≤ P.cut s) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg := by
  linarith only [R.rank_tiny hr hc, Real.log_nonneg R.one_le]

theorem rough_rank (f : P.Frame ℂ) {H : P.Gate ℂ} (hc : r ≤ P.cut s)
    (h : ∀ w, LowRank r (H w)) :
    Bill (P.view g) (P.run f H) (P.aim g - 10000 * Real.log s) := by
  have hr := (h Classical.ofNonempty).nonneg
  choose A B e using fun w => (h w).factor_fin
  have : (fun w => A w * B w) = H := funext e
  rw [← this]
  exact R.rough_drop (R.rank_tiny hr hc) f A B

variable (D : Program P s n)

private theorem bound_clean (q : D.Key → ℂ) (v : Emb qbar) (w : P.Rail) (t o : P.Msg) :
    Bound v (D.gate (free ∘ q) w t o) (v.arch (5 * logCard P.Msg)) := by
  refine (Bound.sum (a := 0) ?_).mono (by rw [add_zero]; exact v.arch_mono (D.paths R))
  intro p
  rw [Program.term, Program.office, Program.spine]
  repeat' with_reducible apply Bound.mul₀
  · split
    · exact Bound.one
    · exact Bound.zero
  all_goals exact Bound.free _

theorem packet_clean [NeZero n] (q : D.Key → ℂ) (f : P.Frame ℂ) {H : P.Gate ℂ}
    (hc : r ≤ P.cut s) (h : ∀ w, LowRank r (H w))
    {B : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B) :
    P.run f (D.gate q + H) ∈
      packet (P.layout g) B ((P.aim g - (s : ℝ)^(-8 : ℤ)) / Real.log 2) := by
  obtain ⟨G, hG, lowG, bG⟩ := low h
  let T := D.gate (free ∘ q)
  have m (σ : Poly →+* ℂ) : spec T σ = D.gate (σ ∘ free ∘ q) :=
    funext (fun _ => D.gate_map ..)
  have e : spec (T + G) actual = D.gate q + H := by
    rw [spec_add, m, hG, show actual ∘ free ∘ q = q from funext (fun _ => actual_free _)]
  rw [← e]
  refine packet_sample f ?_ ?_
  · intro v w t o
    have hc' : logCard (Fin ⌊r⌋₊) ≤ 5 * logCard P.Msg := by
      linarith only [R.fin_bound (h w).nonneg hc, logCard_nonneg P.Msg]
    exact ((R.bound_clean D q v w t o).add ((bG v w t o).mono (v.arch_mono hc'))).mono
      (by rw [← v.arch_add]; exact v.arch_mono hB)
  · intro σ f
    rw [spec_add, m, P.run_add]
    exact R.merge R.width (D.price R _ f) (R.rough_rank f hc (lowG σ))

end Regime

def benchmark (P : Shape) (g : Scene) := P.aim g / Real.log 2

def discount (s : ℕ) := (s : ℝ)^(-8 : ℤ)

theorem discount_nonneg : 0 ≤ discount s := by unfold discount; positivity

theorem half_le_log : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_le_one : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem crude_price :
    (P.aim g + 4000) / Real.log 2 ≤ P.benchmark g + 10000 := by
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [half_le_log]

theorem discount_price :
    (P.aim g - discount s) / Real.log 2 ≤ P.benchmark g - discount s := by
  rw [benchmark, sub_div]
  exact sub_le_sub_left (le_div_self discount_nonneg (by positivity) log_le_one) _

/-! ## Arithmetic models -/

variable {S : Type} [Fintype S]

/-- Two-gate core plus a correction J. -/
def model (P : Shape) {K : Type} [CommSemiring K]
    (a : P.X → Matrix S S K) (b : P.Y → Matrix S S K)
    (i : Matrix S P.Msg K) (j : Matrix P.Msg S K) (J : P.Gate K) : P.Gate K :=
  fun w => j * b w.2 * a w.1 * i + J w

section Complex

variable {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}

theorem Reach.model_exists {r err : ℝ} (h : P.Reach r err a b) :
    ∃ (f : P.Frame ℂ) (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ) (J : P.Gate ℂ),
      (∀ w, LowRank (2*r) (J w)) ∧
      ∀ z, ‖P.goal z - P.run f (P.model a b i j J) z‖ ≤ Real.exp err := by
  classical
  obtain ⟨A, B, ha, hb, α, β, γ, i, j, h⟩ := h
  let J : P.Gate ℂ := fun w => j * (B w.2 * A w.1 - b w.2 * a w.1) * i
  let f : P.Frame ℂ := Sum.elim α (Sum.elim β (fun z => γ z.1 z.2.1 z.2.2))
  refine ⟨f, i, j, J, ?_, ?_⟩
  · intro w
    rw [two_mul]
    exact (((hb _).mul_sub_mul (ha _)).mul_left j).mul_right i
  · have e : P.model a b i j J = fun w => j * B w.2 * A w.1 * i := by
      funext w
      simp [model, J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e]
    intro z
    rw [z.goal_eq, norm_sub_rev, run]
    by_cases hp : z.Pass
    · rw [ite_eq_left hp]
      specialize h z.o _ _ _ _ _ _ _ hp.1 hp.2
      unfold Panel.Right
      split
      · rename_i hr
        rw [ite_eq_left hr] at h
        exact h
      · rename_i hr
        rw [ite_eq_right hr] at h
        exact h
    · rw [ite_eq_right hp, ite_eq_right (fun hr => hp (z.pass hr)), sub_self, norm_zero]
      exact (Real.exp_pos _).le

theorem run_close {f : P.Frame ℂ} {H G : P.Gate ℂ} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ Real.exp 0) (hc : ∀ w, MatSmall e (H w - G w)) (z : P.Panel) :
    ‖P.run f H z - P.run f G z‖ ≤ Real.exp e := by
  rw [run, run]
  split
  · rw [← mul_sub, ← Matrix.sub_apply]
    exact (norm_mul_le_exp
      (norm_mul_le_exp (norm_mul_le_exp (hf _) (hf _)) (hf _)) (hc ..)).trans
      (by simp)
  · simpa using (Real.exp_pos e).le

/-- Clean approximations supply approximants in a cheap packet.
No norm bound required on the rank error already in the model. -/
theorem Regime.close_model [NeZero n] (R : P.Regime g s n)
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ} {J : P.Gate ℂ} {f : P.Frame ℂ}
    (dim : Nat.card S = Nat.card P.Msg)
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) (hf : ∀ l, ‖f l‖ ≤ Real.exp 0)
    {r r' e cap : ℝ}
    (hJ : ∀ w, LowRank r (J w))
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    (cl : CleanNear s n (logCard P.A) P.N r' e a b) (he : e ≤ cap)
    (hc : r + 2*r' ≤ P.cut s)
    {B Q : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ packet (P.layout g) B (P.benchmark g - discount s),
      ∀ z, ‖P.run f (P.model a b i j J) z - U z‖ ≤ (2:ℝ) ^ (-Q) := by
  obtain ⟨D, q, h⟩ := cl.fit dim he ha hb hi hj
  unfold Near at h
  choose X low small using h
  have hJX (w) : LowRank (r + 2*r') ((J+X) w) := (hJ w).add (low w)
  refine ⟨_, packet_mono le_rfl discount_price (R.packet_clean D q f hc hJX hB), ?_⟩
  intro z
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine run_close hf (fun w => ?_) z
  rw [model, Pi.add_apply, Pi.add_apply, add_comm (J w) (X w), ← add_assoc,
    add_sub_add_right_eq_sub, ← sub_sub]
  exact (small w).mono hQ

end Complex

variable (a : P.X → Matrix S S qbar) (b : P.Y → Matrix S S qbar)
  (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ)

/-- Sample the endpoints, not the arithmetic gates. Add a sampled correction. -/
def template (J : P.Gate Poly) : P.Gate Poly :=
  P.model (fun x => (a x).map coeff) (fun y => (b y).map coeff) (i.map free) (j.map free) J

theorem spec_template (J : P.Gate Poly)
    {σ : Poly →+* ℂ} {ι : qbar →+* ℂ} (h : ∀ z, σ (coeff z) = ι z) :
    spec (template a b i j J) σ =
      P.model (fun x => (a x).map ι) (fun y => (b y).map ι)
        ((i.map free).map σ) ((j.map free).map σ) (spec J σ) := by
  have m (A : Matrix S S qbar) : (A.map coeff).map σ = A.map ι :=
    Matrix.ext (fun _ _ => h _)
  funext w
  rw [spec, template, model, Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, m, m]
  · rfl
  · exact map_add σ

abbrev stack {X : Type} (a : X → Matrix S S qbar) :=
  fun t : X × S × S => a t.1 t.2.1 t.2.2

/-- Height estimate at grid specialization of the model. -/
theorem height_template {h : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    {J : P.Gate Poly}
    (hJ : ∀ v w t o, Bound v (J w t o) (v.arch (logCard S)))
    (f : P.Frame ℂ) {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f (template a b i j J)) ≤
      Real.log 2 + 3 * logCard S + 2 * h := by
  have a_fin := Set.finite_range (stack a)
  have b_fin := Set.finite_range (stack b)
  have ba := (Emb.Budget.logsAff a_fin).mono ha
  have bb := (Emb.Budget.logsAff b_fin).mono hb
  have bs := Emb.Budget.arch (K := qbar) (logCard_nonneg S)
  have tinc := bs.add ((bs.add ((bs.add (Emb.Budget.zero.add bb)).add ba)).add Emb.Budget.zero)
  have total := (Emb.Budget.arch (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add tinc
  refine height_sample _ ?_ (total.mono (le_of_eq (by ring))) hx
  intro v w t o
  rw [template, model, Matrix.add_apply]
  refine Bound.add (Bound.matMul (Bound.matMul (Bound.matMul ?_ ?_) ?_) ?_ _ _) ?_
  · exact fun _ _ => Bound.free _
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff b_fin (w.2, k, l))
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff a_fin (w.1, k, l))
  · exact fun _ _ => Bound.free _
  · exact (hJ v w t o).mono (by linarith only [ba.nonneg v, bb.nonneg v, bs.nonneg v])

/-- Bridge to transfer. Reference witnesses, combined with the clean
approximation hypotheses, give a point near the goal
in a Zariski closure of savings. -/
theorem Regime.sample_witness [NeZero n]
    (R : P.Regime g s n)
    (dim : Nat.card S = Nat.card P.Msg)
    {r r' err e h cap B H δ Q : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    (reach : P.Reach r err (fun x => (a x).map (↑)) (fun y => (b y).map (↑)))
    (save : Often δ (fun σ =>
      let a' x := (a x).map (fun z => (σ z : ℂ))
      let b' y := (b y).map (fun z => (σ z : ℂ))
      (∀ x, MatSmall cap (a' x)) ∧
      (∀ y, MatSmall cap (b' y)) ∧
      CleanNear s n (logCard P.A) P.N r' e a' b'))
    (he : e ≤ cap) (hr' : 0 ≤ r')
    (hc : 2*r + 2*r' ≤ P.cut s)
    (hB₀ : 0 ≤ B)
    (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hH : Real.log 2 + 3 * logCard S + 2 * h ≤ H)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ zcl {V | ∃ T, Saving (P.layout g) B (P.benchmark g + 10000)
          (P.benchmark g - discount s) H δ Q T ∧ (fun z => (T z : ℂ)) = V},
      ∀ z, ‖P.goal z - U z‖ ≤ Real.exp err := by
  obtain ⟨f, i, j, M, hM, near⟩ := reach.model_exists
  obtain ⟨J, hJ, lowJ, boundJ⟩ := low hM
  let G := template a b i j J
  refine ⟨actual ∘ sample f G, mem_zcl_of_map_grid embed (sample f G) _
    (fun _ => infinite_roots qbar) ?_ id, ?_⟩
  swap
  · rw [actual_sample, spec_template (ι := embed) _ _ _ _ _ actual_coeff,
      actual_mat, actual_mat, hJ]
    exact near
  intro x hx
  refine ⟨eval x ∘ sample f G, ⟨?_, ?_, ?_⟩, rfl⟩
  · change (embed.comp (eval x)) ∘ sample f G ∈ _
    rw [map_sample]
    exact packet_mono le_rfl crude_price (R.packet_crude _ _ hB₀)
  · have hm := R.fin_bound (hM Classical.ofNonempty).nonneg (by linarith only [hc, hr'])
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]] at hm
    exact (height_template _ _ _ _ ha hb
      (fun v w t o => (boundJ v w t o).mono (v.arch_mono hm)) f hx).trans hH
  · refine save.mono le_rfl ?_
    rintro σ ⟨ha', hb', cl⟩
    let ι := embed.comp σ.toAlgHom.toRingHom
    let φ := ι.comp (eval x)
    change ∃ U ∈ packet (P.layout g) _ _, ∀ z, ‖(φ ∘ sample f G) z - U z‖ ≤ _
    have maps (z) : φ (coeff z) = ι z := congrArg ι (eval_coeff x z)
    rw [map_sample, spec_template _ _ _ _ _ maps]
    exact R.close_model dim (fun _ _ => grid_free hx ι _) (fun _ _ => grid_free hx ι _)
      (fun _ => grid_free hx ι _) (lowJ φ) ha' hb' cl he hc hB hQ

end Shape

end OAI.NumberTheory.Transcendence.Exponential.Braid

module

import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteLaws
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
public import OAI.NumberTheory.Transcendence.Curves.RCost.Division
public import OAI.NumberTheory.Transcendence.Curves.RCost.Lift
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
public import OAI.NumberTheory.Transcendence.Curves.Cover.Different
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit

/-!
# Short-twist height estimate

Proof of `DetCost` from `Cover.WindowKit`. Also assembly step for `Cover.LiftKit`
from `Cover.SpectralKit`, now that we have global frames.

This is an alternate implementation of Paper 1's adelic covolume-difference
argument (§R). It needs only elementary exact-sequence bounds for gauges,
and windows of fixed length depending on the puncture polynomial (not on the
cover). See `Division` etc for the local estimates. Proof sketch (ignoring errors):

* A a cover, T a regular splitting cover; W = spaces of sections,
  D = deg(d) + 1, B = 2D. Cost on W(n) is computed with n+1 jets.
  For short twists n ≥ D, cost on W(n) of A is independent of n,
  by adding these jets through the ordinary evaluation sequence.
  Call this cost a. Similarly t for T.
* W(B) modulo d·W(D), for A or T, is the boundary space H. It has cost ≤0 by
  the resulting exact sequence. Also it satisfies detection (so all subspaces have
  nonnegative cost): use leading Puiseux coefficients.
* Now pull W(B) ⊗ W(B) (for A, T respectively) back along the diagonal on the
  line. Target is deg(A) copies of W(2B) for T. Image contains the bulk subspace
  of multiples of d, of total cost deg(A)·t. The leftover edge space has cost ≤0
  by descent to a quotient of H ⊗ H (using detection). Thus the image's cost
  is at most deg(A)·t.
* By bounded division, the difference of costs of W(B)⊗W(B) and W(B−1)⊗W(B−1)
  is bounded above by the cost of that image. But by tensor product formulas
  this difference is deg(A)·t + deg(T)·a. This implies a ≤ 0.
* Put back the errors: final upper bound O(deg(A) log(2+deg(A)+deg(T))).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost
open Cover

section
variable {k : Type} [Field k] [CharZero k] {L : Line k} (A : Cover L)

theorem framed : Framed A := by
  refine ⟨A.frame, fun i => (A.frame.wt_le i).trans (Nat.le_succ _), fun i => ?_⟩
  simpa [D] using A.frame.d_traceDual_W i

namespace Short

scoped instance : Frameable A := by
  obtain ⟨F,hw,hd⟩ := framed A
  exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩

end Short
end

theorem assemblyStepLift [SpectralKit] : LiftKit := liftKit framed

/-! ## Branch detection -/

namespace Short

open LaurentSeries Arith Arith.Gauge

variable {L : Line qbar} {A : Cover L} {c : qbar}

def threshold (L : Line qbar) (e : ℕ+) : Option qbar → ℤ
  | none => -(pred L : ℤ) * e
  | some z => Polynomial.rootMultiplicity z L.d * (e : ℤ)

variable {z : Option qbar} {e : ℕ+} {j : ℤ}

theorem order_mulLow (x : A.W (D L)) (p : A.Branch (.id _) z e) :
    HasOrder (p.val (mulLow A x)) (threshold L e z) := by
  rw [mulLow, mulPunct_apply]
  cases z with
  | none =>
    apply p.hasOrder_none
    refine A.W_mono (show (L.d.natDegree : ℤ) + D L ≤ pred L by unfold pred; omega)
      (mul_mem_W (A.polynomial_mem_W fun _ => le_rfl) x.property)
  | some z =>
    rw [map_mul, punct, IsScalarTower.algebraMap_apply (Polynomial qbar) L.R A,
      p.algebraMap_apply]
    simpa [threshold, Line.order_subst_some] using
      (hasOrder_order (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
        (p.hasOrder_some x.property.1)

theorem zero_H {x : A.W (B L)}
    (h : ∀ z : Option qbar, (∀ w ∈ z, L.d.eval w = 0) →
      ∀ e, A.Unwinds (.id _) z e → ∀ p : A.Branch (.id _) z e,
        HasOrder (p.val x) (threshold L e z)) :
    toH A x = 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (.id _) none
  obtain ⟨y,hy,hx⟩ := divide_d (n := pred L) (a := x.val) (IsAlgClosed.splits _)
    (fun z hz => by
      obtain ⟨e,he⟩ := A.exists_unwinds (.id _) (some z)
      exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
    he (h none (by simp) e he)
  rw [toH, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨⟨y,by simpa [pred] using hy⟩, Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩

def testH (hj : j < threshold L e z) (p : A.Branch (.id _) z e) :
    H A →ₗ[qbar] qbar :=
  Submodule.liftQ _
    { toFun := fun x => (p.val x).coeff j
      map_add' := by intro x y; rw [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := by
        intro r x
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul, p.val.commutes]
        change (algebraMap _ _ r * p.val x).coeff j = _
        rw [← Algebra.smul_def, HahnSeries.coeff_smul, RingHom.id_apply] }
    (by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (hasOrder_iff.mp (order_mulLow x p) j hj))

abbrev Place := Emb qbar

open Real

theorem detect {loss E : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (2 * B L + 2 : ℝ) * loss v ≤ E v) :
    Detect (gh A c) E := by
  intro S hS
  obtain ⟨x0,hx0,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x,rfl⟩ := toH_surjective A x0
  have := mt (zero_H (x := x)) hne
  simp only [hasOrder_iff] at this
  push Not at this
  obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩ := this
  let P (j : ℤ) := ∃ p : A.Branch (.id _) z e,
    ∃ x, toH A x ∈ S ∧ (p.val x).coeff j ≠ 0
  have hb : ∃ b, ∀ j, P j → b ≤ j := by
    cases z with
    | none =>
      exact ⟨- (B L : ℤ) * e, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_none y.property) j hj)⟩
    | some z =>
      exact ⟨0, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_some y.property.1) j hj)⟩
  have hp0 : P j0 := ⟨p0,x,hx0,hc⟩
  obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩ := Int.exists_least_of_bdd hb ⟨j0,hp0⟩
  refine ⟨testH ((min j0 hp0).trans_lt hj0) p, ⟨_,hy,hc'⟩, fun v a ha => ?_⟩
  apply le_mul_quotient (toH_surjective A) (exp_nonneg _)
  rintro b rfl
  have hm := (gw_semi (c := c) (v := v)).nonneg b
  refine ((h v).leading (j := j) b.property hm (short_gw c v b).jets hz he ?_ p).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
  exact fun q => hasOrder_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (min i ⟨q,b,ha,hn⟩)

/-! ## Dimension and loss budgets -/

abbrev wide (A : Cover L) := twistCap L * (A.deg+1)

theorem cap_lt_wide (A : Cover L) : cap A < wide A := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold twistCap D; omega)

/-- The budget E can absorb arch losses up to dimension n. -/
structure Book (E : Place → ℝ) (n : ℕ) : Prop where
  light : Light E
  arch_le (v) : arch v (log (n+1)) ≤ E v

variable {E : Place → ℝ} {n : ℕ}

namespace Book
variable (h : Book E n)
include h

theorem nonneg (v) : 0 ≤ E v :=
  (arch_nonneg v (log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))).trans (h.arch_le v)

theorem mono {m : ℕ} (hm : m ≤ n) : Book E m :=
  ⟨h.light, fun v => le_trans (arch_mono _ (log_le_log (by positivity) (by gcongr))) (h.arch_le v)⟩

theorem arch_lt (v) {m : ℕ} (hm : m ≤ n+1) : arch v (log m) ≤ E v := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa using h.nonneg v
  exact le_trans (arch_mono _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.arch_le v)

theorem mean_nonneg : 0 ≤ mean E := Gauge.mean_nonneg h.light h.nonneg

theorem log_le : log (n+1) ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) h.light h.arch_le

end Book

structure Deck (A : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A) where
  ord : Ordinary A c
  station (v) : Station v A c (exp (E v))
  detect : Detect (gh A c) E

theorem fixed (hc : L.d.eval c ≠ 0) :
    ∃ F : Place → ℝ, Light F ∧ (∀ v, 0 ≤ F v) ∧
      ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)) := by
  let d := boundary L c 1
  let x (i : Bool × Fin (len L)) := PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
  have hx := Emb.budget_logsAff (Set.finite_range x)
  refine ⟨_, hx.light, hx.nonneg, fun v => ⟨?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · simpa [boundary, PowerSeries.isUnit_iff_constantCoeff, Polynomial.taylor_coeff_zero] using hc
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (true, ⟨i,hi⟩)
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (false, ⟨i,hi⟩)

theorem makeDeck (hc : L.d.eval c ≠ 0) (b : Book E (wide A))
    (hf : ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
    {loss : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (3 * len L) * loss v ≤ E v) :
    Deck A c E := by
  have ord := A.isSplitting (τ := .id _) hc
  refine ⟨b.mono (cap_lt_wide A).le, ord, fun v => {
    ord
    frame := framed A
    carry := ?_
    boundary := ⟨_,hf v⟩
    grow := ?_
    bdry := hf v
    size := fun m hm => exp_le_exp.mpr (b.arch_lt v (Nat.le_succ_of_le hm))
  }, detect h ?_⟩
  · refine ⟨one_le_exp (b.nonneg v), ?_⟩
    by_cases hv : IsArch v
    · right
      have hv' := b.arch_le v
      rw [arch_eq hv] at hv'
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
      norm_cast
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right _ (by unfold len top B twistCap D; omega)
    · exact Or.inl (System.nonarch v hv)
  · intro n hn x hx M hm hs
    refine ShortJet.of_jets (fun i => ((h v).extend hx hm hs.jets _ i).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
        (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
    exact_mod_cast show 2*n+len L+1 ≤ 3*len L by omega
  · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top; push_cast; linarith)
      (h v).nonneg) (hl v)
/-- Joint budget of losses for two covers on the same line. -/
structure Joint (A T : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A * cap T) where
  lhs : Deck A c E
  rhs : Deck T c E

theorem log_wide (A T : Cover L) :
    log (↑(wide A * wide T) + 1) ≤
      2 * log (twistCap L + 1) + 2 * log (A.deg + T.deg + 2) := by
  let s := (twistCap L : ℝ) + 1
  let r := (A.deg : ℝ) + T.deg + 2
  have ha : (wide A : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ht : (wide T : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  rw [← mul_add, ← log_mul hs.ne' hr.ne', two_mul, ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
  push_cast; nlinarith

theorem exists_joint [WindowKit] (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ E, Joint A T c E ∧ mean E ≤ C * log (A.deg + T.deg + 2) := by
  obtain ⟨F,hF,hF0,hFv⟩ := fixed hc
  obtain ⟨C,hC,win⟩ := WindowKit.bound L c hc
  let K := (3 : ℝ) * len L
  have hK : 0 ≤ K := by unfold K; positivity
  let a := mean F + 2 * log (twistCap L + 1)
  have ha : 0 ≤ a := add_nonneg (mean_nonneg hF hF0)
    (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 + a / log 2 + K*C, by
    have := div_nonneg ha h2.le
    have := mul_nonneg hK (zero_le_one.trans hC)
    linarith, fun A T hA hT => ?_⟩
  obtain ⟨loss,b,_,hw⟩ := win T.deg
  let W := wide A * wide T
  let s := log (W+1)
  have hs (v : Place) : 0 ≤ arch v s := arch_nonneg v (log_nonneg (by simp))
  let E (v : Place) := F v + K * loss v + arch v s
  have hkl := Light.const_mul K (show Light loss from b.light)
  have boo : Book E W :=
    ⟨(hF.add hkl).add (light_arch s), fun v => le_add_of_nonneg_left
      (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
  have deck (S : Cover L) (hS : S.SplitBy T) (hle : wide S ≤ W) :
      Deck S c E := by
    refine makeDeck hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
      (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
        (le_add_of_nonneg_right (hs v))))) (hw (hS.budget hT))
      (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
  have pos (S : Cover L) : 1 ≤ wide S := (cap_lt_wide S).trans_le' (Nat.zero_le _)
  refine ⟨E, ⟨boo.mono (Nat.mul_le_mul (cap_lt_wide A).le (cap_lt_wide T).le),
    deck A hA (Nat.le_mul_of_pos_right _ (pos T)),
    deck T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩, ?_⟩
  let z := log (A.deg + T.deg + 2)
  have hz : a ≤ a / log 2 * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
  have hl : mean loss ≤ C*z :=
    b.cost.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
  unfold E
  rw [mean_add (hF.add hkl) (light_arch s), mean_arch, mean_add hF hkl, mean_mul _ (show Light loss from b.light)]
  unfold s W
  unfold a z at *
  linear_combination hz + K * hl + log_wide A T

/-! ## Cost manipulation -/

open Module Function
open scoped TensorProduct

-- synthesis for tensor products of quotients etc.
set_option maxSynthPendingDepth 8

abbrev rankOf (V : Type) [AddCommGroup V] [Module qbar V] := finrank qbar V

def err (E : Place → ℝ) (n : ℕ) := n * mean E

abbrev costOf {V : Type} [AddCommGroup V] [Module qbar V]
    (v : Place → V → ℝ) := cost v

namespace Book
variable (b : Book E n)
include b

theorem err_nonneg : 0 ≤ err E n := mul_nonneg (by positivity) b.mean_nonneg

theorem scaled {m : ℕ} (hm : m ≤ n) {p x : ℝ} (hp : 0 ≤ p) (hx : x ≤ p * mean E) :
    m * x ≤ p * err E n := by
  unfold err
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.mean_nonneg))

theorem scale_exp {m : ℕ} (hm : m ≤ n) (p : ℕ) :
    m * mean (fun v => (p : ℝ)*E v) ≤ p * err E n := by
  rw [mean_mul _ b.light]
  exact b.scaled hm (by positivity) le_rfl

theorem log_small {m : ℕ} (hm : m ≤ n) : log m ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) b.light
    (fun v => b.arch_lt v (Nat.le_succ_of_le hm))

theorem sized {m : ℕ} (hm : m ≤ n) {x : ℝ} (hx : x ≤ mean E) :
    m*x ≤ err E n := by simpa using b.scaled hm zero_le_one (by simpa using hx)

variable {U V W : Type} [AddCommGroup U] [Module qbar U]
  [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
  [AddCommGroup W] [Module qbar W]
  {i : U →ₗ[qbar] V} {j : V →ₗ[qbar] W}
  {f : Place → U → ℝ} {g : Place → V → ℝ} {h : Place → W → ℝ}

section
variable (d : rankOf V ≤ n) (hf : Good f) (hg : Good g) (hh : Good h)
  (hi : Function.Injective i) (hj : Surjective j) (he : LinearMap.ker j = LinearMap.range i)
  (p q : ℕ)
include d hf hg hh hi hj he

theorem middle_le
    (hp : ∀ v x, g v (i x) ≤ exp (E v)^p * f v x)
    (hq : ∀ v y, quotient (g v) j y ≤ exp (E v)^q * h v y) :
    cost g ≤ cost f + cost h + (p+q : ℝ)*err E n := by
  refine (hg.cost_exact_le_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  linear_combination
    b.scale_exp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q

theorem le_middle
    (hp : ∀ v x, f v x ≤ exp (E v)^p * g v (i x))
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^q * g v y) :
    cost f + cost h ≤ cost g + (p+q+1 : ℝ)*err E n := by
  refine (hg.le_cost_exact_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  have di := (LinearMap.finrank_le_finrank_of_injective hi).trans d
  linear_combination
    b.scale_exp di p + b.sized di (b.log_small d) +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end

theorem detected (d : rankOf V ≤ n) (hg : Good g) (hh : Good h)
    (hj : Surjective j)
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^3 * g v y)
    {D : Place → ℝ} (det : Detect g D) (bd : Light D) (hd : mean D ≤ 3 * mean E) :
    cost h ≤ cost g + 8 * err E n := by
  let S := LinearMap.ker j
  have hs := hg.submodule S
  have h1 := b.le_middle d hs hg hh S.subtype_injective hj
    (Submodule.range_subtype _).symm 0 3 (by simp) hq
  have ds := S.finrank_le.trans d
  push_cast at h1
  linear_combination h1 + (det.submodule S).le_cost hs bd +
    b.scaled ds (by norm_num) hd + b.sized ds (b.log_small ds)
end Book

theorem swap_err {d m n : ℕ} (hd : d ≤ m) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E n) :
    d*x ≤ p*err E (m*n) := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold err
  rw [Nat.cast_mul, mul_left_comm, ← mul_assoc (d:ℝ)]
  gcongr

theorem swap_err' {d m n : ℕ} (hd : d ≤ n) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E m) :
    d*x ≤ p*err E (m*n) :=
  Nat.mul_comm n m ▸ swap_err hd h hp hx

theorem len_twist (L : Line qbar) : len L ≤ twistCap L := by
  unfold len top B twistCap D
  omega

/-! ## Cost transport in the twist, by ordinary evaluation -/

abbrev wc (A : Cover L) (c : qbar) (n : ℕ) := costOf (gw A c n)
abbrev base (A : Cover L) (c : qbar) := wc A c (D L)

namespace Deck
variable (a : Deck A c E)
include a

theorem good (n) : Good (P := Place) (gw A c n) := gw_good Place a.ord n
theorem hgood : Good (P := Place) (gh A c) := gh_good Place a.ord

theorem transport (hn : D L ≤ n) (hl : n < len L) :
    wc A c n - base A c ≤ 7 * err E (cap A) ∧
    base A c - wc A c n ≤ 2 * err E (cap A) := by
  let j := n - D L
  have e : j + D L = n := Nat.sub_add_cancel hn
  have ez : (j : ℤ) + D L = n := by omega
  have hi := A.Wshift_injective c j ez.le
  have he := A.frame.ker_Wjets a.ord ez
  have hj : Surjective (A.Wjets n c j) := A.frame.Wjets_surjective a.ord fun i => by
    have := A.frame.wt_le i
    unfold D at e; omega
  have dn := dim_bound A (hl.trans_le (len_twist L))
  have dj := (LinearMap.finrank_le_finrank_of_surjective hj).trans dn
  rw [finrank_fintype_fun_eq_card] at dj
  unfold base wc costOf
  constructor
  · have h := a.middle_le dn (a.good _) (a.good _) good_sup hi hj he 0 7
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v y => by
        obtain ⟨x,rfl,hx⟩ := (a.station v).jets_lift hl e.le y
        exact (gw_semi.quotient_le _ _).trans hx)
    simp only [Nat.cast_zero, Nat.cast_ofNat] at h
    linear_combination h + cost_sup_le_zero (P := Place) (ι := J A c j)
  · have h := a.le_middle dn (a.good _) (a.good _) good_sup hi hj he 0 0
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v x => by rw [pow_zero, one_mul]; exact gw_jets v (by omega) x)
    simp only [Nat.cast_zero] at h
    linear_combination h + le_cost_sup (P := Place) (ι := J A c j) + a.sized dj (a.log_small dj)

theorem longer (hn : D L ≤ n) (hl : n < len L) {l : ℕ}
    (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ base A c + 8 * err E (cap A) := by
  refine ((jetGauge_good Place a.ord hl₁).cost_le_add (a.good _) a.light
    (fun v => (a.station v).gw_long hl hl₂)).trans ?_
  linear_combination (a.transport hn hl).1 +
    a.sized (dim_bound A (hl.trans_le (len_twist L))) le_rfl

end Deck

theorem b_len (L : Line qbar) : B L < len L := by unfold len top; omega
theorem d_b (L : Line qbar) : D L ≤ B L := Nat.le_add_right ..
theorem b_cap (L : Line qbar) : B L < twistCap L := (b_len L).trans_le (len_twist L)

/-! ## The boundary costs -/

theorem Deck.boundary_cost (a : Deck A c E) :
    costOf (gh A c) ≤ 11 * err E (cap A) := by
  have h := a.le_middle (dim_bound A (b_cap L)) (a.good (D L)) (a.good _) a.hgood
    (mulPunct_injective A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
    (fun v => (a.station v).le_punct _ (b_len L))
    (fun v x => by rw [pow_zero, one_mul]; exact gw_semi.quotient_le _ _)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  linear_combination h + (a.transport (d_b L) (b_len L)).1

namespace Joint

variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b

theorem igood (f : Fin A.deg → A →ₐ[L.R] T) : Good (P := Place) (gi f c) :=
  gi_good Place f b.rhs.ord

theorem egood (hc : Contains f) : Good (P := Place) (hc.ge c) :=
  hc.ge_good Place b.rhs.ord

theorem edge_cost (hc : Contains f) :
    costOf (hc.ge c) ≤ 30 * err E (cap A * cap T) := by
  obtain ⟨e,s,he⟩ := hc.edge_descent
  have ha := b.lhs.hgood
  have ht := b.rhs.hgood
  have d := b.lhs.detect.tensor b.rhs.detect ha ht
  refine (b.detected (dim_H_tensor A T) (ha.tensor ht) (b.egood hc) s
    (fun v => (b.lhs.station v).descent_le (b.rhs.station v) hc e he)
    d ((b.light.add b.light).add (light_arch _)) ?_).trans ?_
  · rw [mean_add (b.light.add b.light) (light_arch _), mean_add b.light b.light, mean_arch]
    linear_combination b.rhs.log_small (dim_H T)
  · linear_combination (ha.cost_tensor ht).1 +
      swap_err' (dim_H T) b.mean_nonneg (by norm_num) b.lhs.boundary_cost +
      swap_err (dim_H A) b.mean_nonneg (by norm_num) b.rhs.boundary_cost

/-- The image has bulk contribution from the splitting cover only. -/
theorem image_cost (hc : Contains f) :
    costOf (gi f c) ≤ A.deg * base T c + 40 * err E (cap A * cap T) := by
  have gm := b.rhs.good (mid L)
  have h := b.middle_le (dim_image f) gm.copies (b.igood f) (b.egood hc)
    hc.bulk_injective hc.toEdge_surjective (Submodule.ker_mkQ _) 3 0
    (fun v => Station.bulk_le (b.rhs.station v) hc)
    (fun v z => by rw [pow_zero, one_mul])
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  have hh := (gm.cost_copies (κ := Fin A.deg)).1
  rw [Fintype.card_fin] at hh
  have t := (b.rhs.transport (n := mid L) (Nat.le_add_left ..)
    (by unfold mid len top B; omega)).1
  have hd : A.deg ≤ cap A := Nat.le_mul_of_pos_left _ (by unfold twistCap D; omega)
  linear_combination h + hh + b.edge_cost hc + swap_err hd b.mean_nonneg (by norm_num) t

/-! ## The diagonal sequence and conclusion -/

theorem tw_good (n : ℕ) : Good (P := Place) (gtw A T c n) :=
  gtw_good Place b.lhs.ord b.rhs.ord n

theorem along (hf : Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T) := by
  let u := Classical.ofNonempty (α := Place)
  have h := b.middle_le (dim_TW A T (b_cap L)) (b.tw_good (pred L)) (b.tw_good (B L)) (b.igood f)
    ((b.lhs.station u).diff_injective (b.rhs.station u))
    (show Surjective (onto f) from LinearMap.surjective_rangeRestrict _)
    ((b.lhs.station u).ker_onto (b.rhs.station u) hf) 2 12
    (fun v => (b.lhs.station v).diff_le (b.rhs.station v) (b_len L))
    (fun v y => by
      obtain ⟨x,rfl,hx⟩ := (b.lhs.station v).onto_lift (b.rhs.station v) hf y
      exact (((b.tw_good (B L)).seminorm v).quotient_le _ _).trans hx)
  simp only [Nat.cast_ofNat] at h
  linear_combination h + b.image_cost (contains f hf)

def term (A T : Cover L) (c : qbar) (n : ℕ) :=
  rankOf (T.W n) * base A c + rankOf (A.W n) * base T c

theorem approx_term (hn : D L ≤ n) (hl : n < len L) :
    costOf (gtw A T c n) - term A T c n ≤ 14 * err E (cap A * cap T) ∧
    term A T c n - costOf (gtw A T c n) ≤ 5 * err E (cap A * cap T) := by
  have a := b.lhs.transport hn hl
  have t := b.rhs.transport hn hl
  have l := hl.trans_le (len_twist L)
  have d := dim_TW A T l
  have h := (b.lhs.good n).cost_tensor (b.rhs.good n)
  unfold term
  constructor
  · linear_combination h.1 +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.1 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.1
  · linear_combination h.2 + b.sized d (b.log_small d) +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.2 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.2

theorem diagonal (hf : Splits f) :
    T.deg * base A c ≤ 73 * err E (cap A * cap T) := by
  have hp : D L ≤ pred L := Nat.le_add_right ..
  have jump (A : Cover L) : rankOf (A.W (B L)) = rankOf (A.W (pred L)) + A.deg := by
    have := dim_jump A (pred L) 1 hp
    rw [one_mul] at this
    exact this
  have e : term A T c (B L) - term A T c (pred L) =
      T.deg * base A c + A.deg * base T c := by
    rw [term, term, jump, jump]
    simp only [Nat.cast_add]
    ring
  linear_combination b.along hf + (b.approx_term (d_b L) (b_len L)).2 +
    (b.approx_term hp ((Nat.lt_succ_self _).trans (b_len L))).1 - e

end Joint

theorem joint_bound {T : Cover L} (b : Joint A T c E) (hf : A.SplitBy T) (hT : T.Regular)
    (hn : D L ≤ n) (hl : n < len L) {l : ℕ} (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ ((73 * twistCap L + 8) * twistCap L) * A.deg * mean E := by
  obtain ⟨f,hf⟩ := hf
  have d := b.diagonal hf
  have t := b.lhs.longer hn hl hl₁ hl₂
  have ht : 0 < (T.deg : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT.right
  unfold err cap at d t
  simp only [Nat.cast_mul] at d t ⊢
  apply le_of_mul_le_mul_left _ ht
  linear_combination d + (T.deg : ℝ) * t

theorem assemblyStepHeight [WindowKit] : DetCost where
  spec L c hc := by
    obtain ⟨C,hC,h⟩ := exists_joint hc
    let K := ((73 : ℝ) * twistCap L + 8) * twistCap L
    have ht : 1 ≤ (twistCap L : ℝ) := by
      exact_mod_cast show 1 ≤ twistCap L by unfold twistCap D; omega
    have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) ht
    refine ⟨K*C, one_le_mul_of_one_le_of_one_le hk hC, ?_⟩
    intro A T hf hT n hn hn' l hl hl'
    obtain ⟨E,b,hE⟩ := h A T hf hT
    have e : len L = 4 * (L.d.natDegree + 1) + 2 := by unfold len top B D; omega
    refine (joint_bound b hf hT hn (by omega) hl (by omega)).trans ?_
    have hk' : 0 ≤ K := zero_le_one.trans hk
    change K * _ * _ ≤ _
    linear_combination (K * A.deg) * hE

end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves

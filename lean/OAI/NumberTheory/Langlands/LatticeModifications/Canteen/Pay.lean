module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.RecipeLaw.Recipe

/-!
# Receipt comparison into trace comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall MeasureTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {P : Layer S.duo}
    {I : Type} {b : I → Badge S (baseAlg R.k)} {b' : I → Badge S.duo (baseAlg R.k)}
    {D : Setting R} {D' : Setting R.duo} {s : ∀ i, Stripe (b' i) D'}
    {ν : LocallyConstant D.Stone ℝ →ₗ[ℝ] ℝ} {ν' : LocallyConstant D'.Stone ℝ →ₗ[ℝ] ℝ} {v : ℝ}

lemma Belt.pay (h : Belt (D := D) b b' s O P ν ν' v) (i : I)
    {g : LocallyConstant D.Stone ℝ} {g' : LocallyConstant D'.Stone ℝ}
    (nn : 0 ≤ ν g / R.Haar.real (b i).stabilizer)
    (inv : ∀ d j, j ∈ (b' i).stabilizer → g' (MulOpposite.op j • d) = g' d)
    (dry : ∀ d, (s i).mask d ≠ 1 → g' d = 0)
    (eq : ∀ d d', d' ∈ (s i).good → g' d' = g d) :
    v * (ν g / R.Haar.real (b i).stabilizer) ≤ ν' g' / R.duo.Haar.real (b' i).stabilizer := by
  let m := R.Haar.real (b i).stabilizer
  let a := ν g / m / (ν 1 / m)
  have ha : a * (ν 1 / m) = ν g / m := div_mul_cancel₀ _ (h.positive i).ne'

  have hg : g' = a • (s i).mask := by
    ext d
    change _ = a * (s i).mask d
    rcases (s i).binary d with hd | hd
    · rw [hd, mul_zero]
      exact dry d (by rw [hd]; norm_num)
    rw [hd, mul_one]
    obtain ⟨j, hj, e⟩ := (s i).hit d hd
    have constant : g = g' d • 1 := by
      ext x
      change _ = g' d * 1
      rw [← eq x _ e, inv d j hj, mul_one]
    apply mul_right_cancel₀ (show ν 1 / m ≠ 0 from (h.positive i).ne')
    rw [ha, constant, map_smul, smul_eq_mul, mul_div_assoc]
  rw [hg, map_smul, smul_eq_mul, mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.size i) (div_nonneg nn (h.positive i).le))
  rw [← mul_assoc, ha, mul_comm v]

open Lintel

variable {X : Farm O}

/-- An integral effective vertical coupon. -/
structure Fire (X : Farm O) where
  L : VLine X.param
  s : L.Sec
  ext : L.Extends s
  invariant : L.line.sheaf.Inv s

namespace Fire

variable (u : Fire X)

def stroke : Cup.Stroke X.gd := ⟨_, _, u.invariant⟩

def atTouch (a : X.param.Touch) : ℝ := a.val u.L.div

lemma nonneg (a) : 0 ≤ u.atTouch a :=
  a.val_nonneg (VDiv.effective_div.mpr ⟨_, u.ext⟩)

def refund (A : X.Crop) (x : EPicR X.special.gd) : ℝ :=
  ∑ i, u.atTouch (A.row i) * A.load x i

lemma refund_nonneg {A : X.Crop} (h : A.Honest) {x} (hx : x ∈ X.special.gd.weak) :
    0 ≤ u.refund A x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (u.nonneg _) (h.load_nonneg (Farm.mild_of_weak hx _))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

lemma refund_eq {A : X.Crop} {d θ μ} (ha : A.Minted d θ μ) (x) :
    u.refund A x = bounty μ X (O.fdim d) θ u.stroke (List.replicate d x) / d.factorial := by
  simpa only [refund, atTouch, Farm.Crop.load, ha.dim, Parameter.Touch.eval_of]
    using! ha.cap_all u.ext (List.replicate d x) (List.length_replicate ..)

end Fire

lemma cash_refunds {A : X.Crop} {t : Ticket X} {n : ℕ} [Fintype I] {u : I → Fire X}
    (e : ∀ a, (n : ℝ) * Parameter.Touch.eval a t.D = ∑ i, (u i).atTouch a) :
    (n : ℝ) * t.cash A = ∑ i, (u i).refund A t.net := by
  unfold Ticket.cash Fire.refund
  rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, e, Finset.sum_mul]

lemma cash_refund {A : X.Crop} {t : Ticket X} {n : ℕ} {u : Fire X}
    (e : ∀ a, (n : ℝ) * Parameter.Touch.eval a t.D = u.atTouch a) :
    (n : ℝ) * t.cash A = u.refund A t.net := by
  unfold Ticket.cash Fire.refund
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [← mul_assoc, e]

namespace Fire

variable (u : Fire X)

lemma through (h : X.param.Regular) (a : X.param.Touch) :
    a.center ∈ u.stroke.zeros ↔ 0 < u.atTouch a := by
  change a.A.center a.x ∈ u.s.zeroSet ↔ _
  rw [← u.ext.supp h]
  exact u.ext.effective.center h _ _ a.hx

lemma vertical {d} (h : X.Fertile d) : Vertical (M := X) u.stroke := by
  intro x hx
  rw [h.range]
  apply u.ext.effective.subset h.good.toRegular
  rw [u.ext.supp h.good.toRegular]
  exact hx

open Filter

lemma eventually_clears (h : X.param.Good) {d} (hd : VDivR.Eff d) :
    ∀ᶠ l : ℕ in atTop, ∃ u : Fire X, RealCoeff.of u.L.div = l.factorial • d := by
  obtain ⟨n, hn, D, hd, e⟩ := hd
  filter_upwards [eventually_ge_atTop n] with l hl
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn hl
  rw [hm, mul_comm n, mul_smul, e, ← map_nsmul]
  obtain ⟨L, eL, s, hs⟩ := hd.nsmul m
  exact ⟨⟨L, s, hs, hs.inv h⟩, congrArg RealCoeff.of eL⟩

lemma eventually_mul (q : ℚ) (h : 0 ≤ q) :
    ∀ᶠ l : ℕ in atTop, ∃ b : ℕ, (b:ℝ) = l.factorial * (q:ℝ) := by
  filter_upwards [eventually_ge_atTop q.den] with l hl
  obtain ⟨m, hm⟩ := Nat.dvd_factorial q.den_pos hl
  rw [hm]
  refine ⟨m * q.num.toNat, ?_⟩
  have hn : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  have en : q.den * (q : ℝ) = (q.num.toNat : ℕ) := by
    rw [← Int.cast_natCast (n := q.num.toNat), hn]
    exact_mod_cast q.den_mul_eq_num
  rw [Nat.cast_mul, Nat.cast_mul, ← en]
  ring

lemma eventually_eff (p : X.param.Rows) {v} (h : RealCoeff.Rational v) :
    ∀ᶠ m : ℕ in atTop, VDivR.Eff (v + m • VDivR.scalar X.param) := by
  obtain ⟨m, hm⟩ := p.bounded h.neg
  rw [sub_neg_eq_add, add_comm] at hm
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_smul, ← add_assoc]
  exact hm.add (by simpa only [Nat.cast_smul_eq_nsmul] using
    (VDivR.eff_scalar X.param).smul (Nat.cast_nonneg (α := ℚ) i))

end Fire

/-- Clearing denominators on a ticket, after an additive adjustment to
the fee. -/
structure Shield (t : Ticket X) (n : ℕ) (b : ℝ) where
  discount : Fire X
  fee : Fire X
  eval (a) : n * Parameter.Touch.eval a t.D = discount.atTouch a
  charge (a) : fee.atTouch a = n * (Parameter.Touch.eval a t.fee + b)
  stamp : send X.spIncl (issue fee.L.line.val) =
    (n:ℝ) • (t.plain - RealCoeff.map (EPic.forget _) t.net)

open Filter

lemma exists_shield (h : X.param.Good) (r : X.param.Rows)
    {t : Ticket X} (hd : VDivR.Eff t.D) (hf : RealCoeff.Rational t.fee) (c : ℚ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ l : ℕ in atTop, Nonempty (Shield t l.factorial (c + (m:ℝ))) := by
  filter_upwards [Fire.eventually_eff r (hf.add ((VDivR.eff_scalar X.param).rational.smul c))]
    with m hm
  filter_upwards [Fire.eventually_clears h hd, Fire.eventually_clears h hm]
    with l hd hf
  obtain ⟨u, hu⟩ := hd
  obtain ⟨v, hv⟩ := hf
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hu hv
  rw [← Nat.cast_smul_eq_nsmul ℝ m, ← Rat.cast_smul_eq_qsmul ℝ, add_assoc, ← add_smul] at hv
  refine ⟨⟨u, v, fun a => ?_, fun a => ?_, ?_⟩⟩
  · rw [← smul_eq_mul, ← map_smul, ← hu, Parameter.Touch.eval_of]; rfl

  · rw [Fire.atTouch, ← Parameter.Touch.eval_of, hv, map_smul, map_add, map_smul,
      Parameter.Touch.eval_scalar, smul_eq_mul, smul_eq_mul, mul_one]
  · have e := congrArg X.cl hv
    rw [map_smul, map_add, map_smul, X.cl_scalar, smul_zero, add_zero] at e
    rw [Ticket.plain, map_add, add_sub_cancel_left, ← map_smul, ← e, send_issue]
    simp only [Farm.cl, LinearMap.comp_apply, VDivR.cls_of, EPicR.pull_of, RealCoeff.map_of]
    rfl

variable {X' : Farm P} {f : Fan S} {J : f.Jib}

/-- Integral test between a single pair of labels. -/
structure Stitch (J : f.Jib)
    (π : X.space ⟶ O.space) (π' : X'.space ⟶ P.space)
    (view : X.space ⟶ f.yacht)
    (b : Badge S (baseAlg R.k)) (p : O.space.Pt) (p' : P.space.Pt)
    (u : Fire X) (u' : Fire X')
    (x : EPicR X.special.gd) (x' : EPicR X'.special.gd) where
  v : Fire X
  v' : Fire X'
  m : S.Panel → ℕ
  n : ℝ
  hn : n ≠ 0
  c : ℝ
  plain :
    send X.spIncl (issue v.L.line.val) +
    send (X.spIncl ≫ view)
      ((∑ j, (m j : ℝ) • issue (f.yachtEll j)) - c • issue f.yachtLine)
      = -n • RealCoeff.map (EPic.forget _) x
  plain' : send X'.spIncl (issue v'.L.line.val)
      = -n • RealCoeff.map (EPic.forget _) x'
  safe (a : X.param.Touch) : 0 < u.atTouch a →
    a.A.center (view.app a.x) ∉ f.yachtU.zeroSet ∧
    ∀ j, a.A.center (view.app a.x) ∈ (J.V j).zeroSet
  compare (q : Juniper J X X' π π' view b p p') :
    u.atTouch q.a = u'.atTouch q.a' ∧
    (0 < u.atTouch q.a → v'.atTouch q.a' = v.atTouch q.a + ∑ j, m j * q.depth j)

lemma Survey.cashier {r r' π π' view} {t : Ticket X} {t' : Ticket X'} {k c}
    (h : Survey (D := D) J r r' π π' view b b' s t t' k c)
    (hX : X.param.Good) (hX' : X'.param.Good)
    (p : X.param.Rows) (p' : X'.param.Rows) :
    ∃ (n : ℕ) (_ : 0 < n) (u : Fire X) (u' : Fire X'),
      (∀ a, n * Parameter.Touch.eval a t.D = u.atTouch a) ∧
      (∀ a, n * Parameter.Touch.eval a t'.D = u'.atTouch a) ∧
      ∀ i d d', d' ∈ (s i).good →
        ∀ w : Fire X, (∀ a, w.atTouch a ≤ u.atTouch a) →
          (∀ a, Parameter.Touch.center a ∈ ptMap π ⁻¹' {post r (b i) d} →
            w.atTouch a = u.atTouch a) →
          Nonempty (Stitch J π π' view (b i) (post r (b i) d)
            (post r' (b' i) d') w u' t.net t'.net) := by
  obtain ⟨m, hm, hm'⟩ :=
    ((exists_shield hX p h.fits.eff h.fits.rational c).and
      (exists_shield hX' p' h.fits'.eff h.fits'.rational 0)).exists
  obtain ⟨l, ⟨⟨S⟩, ⟨S'⟩⟩, hb⟩ := ((hm.and hm').and (eventually_all.mpr fun j =>
    Fire.eventually_mul _ (h.nonneg j))).exists
  choose e he using hb
  refine ⟨_, Nat.factorial_pos l, _, _, S.eval, S'.eval,
    fun i d d' hd w hle heq => ?_⟩
  have hn : 0 < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have pass (a) (ha : 0 < w.atTouch a) : 0 < a.eval t.D :=
    pos_of_mul_pos_right (by rw [S.eval]; exact ha.trans_le (hle a)) hn.le
  obtain ⟨t₀, ht₀⟩ := h.plain
  refine ⟨⟨S.fee, S'.fee, e, _, hn.ne', l.factorial * t₀,
    ?_, ?_, fun a ha => h.safe _ (pass _ ha), fun q => ?_⟩⟩
  · rw [S.stamp, ht₀, smul_sub, ← map_smul]
    simp_rw [he, mul_smul]
    rw [← Finset.smul_sum, ← smul_sub, ← neg_sub (t₀ • _), smul_neg, map_neg, neg_smul]
    abel
  · rw [S'.stamp, h.plain', zero_sub, smul_neg, neg_smul]
  obtain ⟨e₁, e₂⟩ := h.compare _ d d' hd q
  constructor
  · rw [heq, ← S.eval, ← S'.eval, e₁]
    change ptMap π q.a.center = _
    exact q.through
  intro hq
  rw [S.charge, S'.charge, Rat.cast_zero, zero_add]
  rw [show q.a'.eval t'.fee = _ from sub_eq_iff_eq_add.mp (e₂ (pass _ hq))]
  simp_rw [he, mul_assoc]
  rw [← Finset.mul_sum]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen

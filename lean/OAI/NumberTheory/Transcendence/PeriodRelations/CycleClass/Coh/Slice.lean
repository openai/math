module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Point
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ZeroCycles

/-!
# Cut to points
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

lemma _root_.OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.SP.proper (hx : SP X) : IsProper X.π := by
  have := hx.2; exact IsProjective.isProper _

lemma closed_cod_of_le (hx : SP X) {x y : X.X} (cy : ClosedPt y) (hy : y ≤ x) :
    Order.coheight y = (↑(cod X x + dimZ X x) : ℕ∞) := by
  have := hx.1
  have h := X.π.rdim_eq y
  rw [height_zero.mpr cy, zero_add, ← (X.π.smoothAt y).rdim_of_le hy, X.π.rdim_eq] at h
  rw [← h, add_comm, coheight_eq X, height_eq X, Nat.cast_add]

namespace Weak

variable (w : H.Weak c)
include w

lemma ch_filt (hx : SP X) {r} {a : K0 X.X} (ha : a ∈ K0.filt X.X (r+1)) :
    H.ch c X r a = 0 := by
  have h : K0.filt X.X (r+1) ≤ (H.ch c X r).ker := by
    rw [K0.filt, AddSubgroup.closure_le]
    rintro _ ⟨x,h,rfl⟩
    rw [coheight_eq X] at h
    exact w.ch_low hx x r (by exact_mod_cast h)
  exact h ha

lemma fundamental [CycleIntersection] (hx : SP X) (r : ℕ) (I : X.X.IdealSheafData)
    (hI : X.CodimGE r I.support) :
    H.cycle c X r (X.fundamental r I) = H.ch c X r (K0.closed I) := by
  have h := w.ch_filt hx (hx.prime.fundamental r I hI)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

variable [ChernIdentities.{u}]

lemma generic [CycleIntersection] (hx : SP X) {x : X.X} (g : GenPt x) :
    H.prime c X x = 1 := by
  have := hx.reduced
  have e := point_ker (𝟙 X.X) g
  rw [Scheme.Hom.ker_eq_bot_of_isIso] at e
  rw [H.prime_eq_ch c X x g.coe_zero, K0.prime, show pointIdeal x = ⊥ from e,
    hx.prime.regular.closed_bot, w.splitting.power.ch_zero_line hx]
  rfl

variable [CharZero E]

lemma cut_diff (hx : SP X) (x : X.X) (L : X.X.Line) (b : ℕ) :
    let a := ((K0.difference L : _ → _)^[b]) (K0.prime x)
    (∀ j < cod X x + b, H.ch c X j a = 0) ∧
    H.prime c X x * H.cTotal c X L ^ b =
      H.incl X _ (H.ch c X (cod X x + b) a) := by
  have t := w.splitting.twist
  have p := w.splitting.power
  induction b with
  | zero =>
    simp only [iterate_zero_apply, add_zero, _root_.pow_zero, mul_one]
    exact ⟨w.ch_low hx x, H.prime_eq_ch c X x (coheight_eq X x)⟩
  | succ b ih =>
    obtain ⟨low,e⟩ := ih
    dsimp only
    rw [iterate_succ_apply', K0.difference_apply, ← neg_sub]
    constructor
    · intro j hj
      rw [map_neg, t.ch_twist_sub_eq_zero p hx, neg_zero]
      exact fun i hi => low i (by omega)
    rw [_root_.pow_succ, ← mul_assoc, ← (deg_c c L).comm (by decide), e, ← add_assoc,
      map_neg, t.ch_twist_sub_succ p hx _ _ _ low,
      w.c_inv hx, map_neg _ (c X L), LinearMap.neg_apply, neg_neg, incl_cup]
    rfl

variable [CycleIntersection]

lemma cut_pow (hx : SP X) (x : X.X) (L : X.X.Line) (b : ℕ) {d} (e : d = cod X x + b)
    (I : X.X.IdealSheafData) (hI : X.CodimGE d I.support)
    (cut : ((K0.difference L : _ → _)^[b]) (K0.prime x) = K0.closed I) :
    H.prime c X x * H.cTotal c X L ^ b = H.totalCycle c X d (X.fundamental d I) := by
  subst d
  rw [(w.cut_diff hx x L b).2, cut, ← w.fundamental hx _ I hI, incl_cycle]

variable {x : X.X} {L : X.X.Line} {b : ℕ}

lemma multicut (hx : SP X) (m : MultiCut x L b) (d : ℕ) (e : d = cod X x + b) :
    H.prime c X x * H.cTotal c X L ^ b = H.totalCycle c X d (X.fundamental d m.I) := by
  obtain rfl : b = dimZ X x := by exact_mod_cast m.height.symm.trans (height_eq X x)
  refine w.cut_pow hx _ _ _ e m.I ?_ (m.formula hx.prime)
  subst d
  exact fun y hy => (closed_cod_of_le hx (m.closed _ hy) (m.below hy)).ge

lemma evaluate_cut (hx : SP X) (m : MultiCut x L b)
    {A : Type*} [AddCommGroup A] (f : H.Total X →+ A)
    (v : A) (hv : ∀ y : X.X, ClosedPt y → f (H.prime c X y) = v) :
    f (H.prime c X x * H.cTotal c X L ^ b) = m.degree • v := by
  obtain rfl : b = dimZ X x := by exact_mod_cast m.height.symm.trans (height_eq X x)
  let d := cod X x + dimZ X x
  rw [w.multicut hx m d rfl, ← cycle_sum (X.fundamental d m.I), map_sum, map_sum,
    ← natCast_zsmul v, ← m.coeff_sum d (fun y hy cy => closed_cod_of_le hx cy hy),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun y hy => ?_
  have he := Finsupp.mem_support_iff.mp hy
  have hm := Cycles.support_le.mp (support_fundamental ..) y.1 he
  rw [map_zsmul, map_zsmul, totalCycle_prime, hv y.1 (m.closed _ hm)]

lemma trace_cut (hx : SP X) (m : MultiCut x L b) (t : H.Total X →ₗ[E] E)
    (point : ∀ y : X.X, ClosedPt y → t (H.prime c X y) = 1) :
    t (H.prime c X x * H.cTotal c X L ^ b) = m.degree := by
  simpa using w.evaluate_cut hx m t.toAddMonoidHom 1 point

variable [Transverse] [IsAlgClosed k] [Cutting]

lemma degree_pow (p : PC X d) (hL : L.IsVeryAmple X.π) {x : X.X} (cx : ClosedPt x) :
    ∃ n : ℕ, 0 < n ∧ H.cTotal c X L ^ d = n • H.prime c X x := by
  obtain ⟨y,g⟩ := p.generic
  have hy : Order.height y = d := by rw [height_eq X, gen_dim p.dim g]
  obtain ⟨m,-,hm,-⟩ := Cutting.section_exists p.sp.proper hL hy (U := ⊤) trivial
  refine ⟨m.degree,m.degree_pos hm,?_⟩
  simpa only [AddMonoidHom.id_apply, w.generic p.sp g, one_mul] using
    w.evaluate_cut p.sp m (.id _) _ (fun z cz => w.point_eq p cz cx)

lemma point_ne (p : PC X d) {x : X.X} (cx : ClosedPt x) :
    H.prime c X x ≠ 0 := by
  obtain ⟨L,hL,hn⟩ := w.ample p
  obtain ⟨n,-,e⟩ := w.degree_pow p hL cx
  exact fun h => hn (by rw [e,h,smul_zero])

end Weak

namespace Tracing

variable [CycleIntersection] [ChernIdentities.{u}] [CharZero E]
variable (s : H.Tracing c t)
include s

lemma trace_multicut (hx : SP X) {x : X.X} {L b} (m : MultiCut x L b) :
    t X (H.prime c X x * H.cTotal c X L ^ b) = m.degree :=
  s.trace_cut hx m _ (s.trace_prime hx)

variable [Cutting] [IsAlgClosed k]

lemma degree (hx : SP X) (x : X.X) {L : X.X.Line} (hL : L.IsVeryAmple X.π) :
    ∃ n : ℕ, 0 < n ∧ t X (H.prime c X x * H.cTotal c X L ^ dimZ X x) = (n : E) := by
  obtain ⟨m,-,hm,-⟩ := Cutting.section_exists hx.proper hL (height_eq X x) (U := ⊤) trivial
  exact ⟨m.degree,m.degree_pos hm,s.trace_multicut hx m⟩

lemma prime_ne_zero (hx : SP X) (x : X.X) : H.prime c X x ≠ 0 := by
  have := hx.2
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨n,hn,e⟩ := s.degree hx x hL
  intro h
  rw [h,zero_mul,map_zero] at e
  exact hn.ne (by exact_mod_cast e)

lemma hyper_pow (p : PC X d) {L : X.X.Line} (hL : L.IsVeryAmple X.π) :
    ∃ n : ℕ, 0 < n ∧ t X (H.cTotal c X L ^ d) = (n : E) := by
  obtain ⟨x,g⟩ := p.generic
  simpa only [s.generic p.sp g, one_mul, gen_dim p.dim g] using s.degree p.sp x hL

/-- The prime degree test, hence a nontrivial test for the projection formula. -/
lemma degree_proj (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : X.X)
    (hd : dimZ X x = dimZ Y (f.hom x))
    {L : Y.X.Line} (hL : L.IsVeryAmple Y.π) :
    let z := H.cTotal c Y L ^ dimZ Y (f.hom x)
    t X (H.prime c X x * H.pullTotal f z) =
      f.hom.residueDegree x * t Y (H.prime c Y (f.hom x) * z) := by
  have h1 := height_eq X x
  rw [hd] at h1
  obtain ⟨m,n,-,-,e⟩ := Cutting.scaled hx.proper hy.proper f hL h1 (height_eq Y _)
  dsimp only
  rw [s.pullTotal_pow hx hy, s.pull_cTotal hx hy, s.trace_multicut hx m,
    s.trace_multicut hy n, e, Nat.cast_mul, mul_comm]

end Tracing

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

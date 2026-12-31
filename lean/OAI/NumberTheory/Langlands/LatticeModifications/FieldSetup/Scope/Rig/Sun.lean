module

public import OAI.NumberTheory.Langlands.LatticeModifications.Native
import OAI.AlgebraicGeometry.Langlands.Berk.WPSHOn.Radial
import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve

/-!
# Jensen on a star
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open AlgebraicGeometry.Langlands

open Gale Berk Set Filter _root_.Topology
open scoped Berk

variable {p : Nat.Primes}

structure Separated (q : Finset (K p)) (T₀ : K p) : Prop where
  nonempty : q.Nonempty
  bound (a) (ha : a ∈ q) : ‖a‖ ≤ 1
  sep {a b} : a ∈ q → b ∈ q → a ≠ b → dist a b = 1
  start : ‖T₀‖ ≤ 1
  apart (a) (ha : a ∈ q) : ‖T₀ - a‖ = 1

/-- A star testing at exterior length L, interior length R;
the affinoid extends some positive margin, within L', R'. -/
structure Sun (q : Finset (K p)) (T₀ : K p) (L R L' R' : ℝ) extends
    Separated q T₀ where
  lpos : 0 < L
  rpos : 0 < R
  X : Sheet p
  curve : IsCurve X.A
  T : X.A
  t : X.Pt
  origin : t T = T₀
  outer (s : X.Pt) : ‖s T‖ ≤ Real.exp L'
  inner (s : X.Pt) (a) (ha : a ∈ q) : Real.exp (-R') ≤ ‖s T - a‖
  comparison {v : X.Pt → ℝ} (hv : WPSHOn {x : Berk X.A | Covered (K p) x} (-v))
    {θ lo hi : ℝ} (ht : θ ∈ Ioo 0 1) (eq : (1 - θ)*(q.card * L) = θ*R)
    (left : ∀ᶠ r in 𝓝[>] (-(q.card * L : ℝ)), ∀ s : X.Pt,
      ∏ a ∈ q, ‖s T - a‖ = Real.exp (-r) → lo ≤ v s)
    (right : ∀ᶠ r in 𝓝[>] R, ∀ s : X.Pt,
      ∏ a ∈ q, ‖s T - a‖ = Real.exp (-r) → hi ≤ v s) :
    (1-θ)*lo + θ*hi ≤ v t

variable {q : Finset (K p)} {T₀ : K p} {L R L' R' : ℝ}

lemma Separated.prod_outer (h : Separated q T₀) {x : BLine (K p)} (ho : 1 < x 0) :
    ∏ a ∈ q, x a = (x 0)^q.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun a ha =>
    BLine.eval_of_dist_lt (by simpa using (h.bound a ha).trans_lt ho)

lemma Separated.prod_inner (h : Separated q T₀) {x : BLine (K p)} {a}
    (ha : a ∈ q) (hi : x a < 1) : ∏ b ∈ q, x b = x a := by
  classical
  rw [Finset.prod_eq_single_of_mem a ha]
  intro b hb ne
  have e := h.sep ha hb ne.symm
  rw [BLine.eval_of_lt_dist (show x a < dist a b by rwa [e]),e]

private lemma prod_gt_one (h : Separated q T₀) {x : BLine (K p)}
    (hx : 1 < ∏ a ∈ q, x a) : 1 < x 0 := by
  by_contra! ho
  apply hx.not_ge
  conv_rhs => rw [← Finset.prod_const_one (s := q)]
  apply Finset.prod_le_prod₀ (fun a _ => x.nonneg a)
  exact fun a ha => (x.le_max a 0).trans (max_le ho (by simpa using h.bound a ha))

private lemma prod_lt_one {x : BLine (K p)}
    (hx : ∏ a ∈ q, x a < 1) : ∃ a ∈ q, x a < 1 := by
  by_contra! hn
  exact hx.not_ge (Finset.one_le_prod₀ hn)

private lemma prod_le_outer (h : Separated q T₀) {x : BLine (K p)}
    {r : ℝ} (hr : 1 ≤ r) (hx : ∏ a ∈ q, x a ≤ r^q.card) : x 0 ≤ r := by
  by_contra! ho
  rw [h.prod_outer (hr.trans_lt ho)] at hx
  exact hx.not_gt (pow_lt_pow_left₀ ho (zero_le_one.trans hr) h.nonempty.card_pos.ne')

private lemma make_box (h : Separated q T₀) {l r : K p}
    (hl : 1 < ‖l‖) (hr : ‖r‖ < 1) (hp : 0 < ‖r‖) :
    ∃ b : BLine.Box (K p), ∀ x, x ∈ b.set ↔ x 0 ≤ ‖l‖ ∧ ∀ a ∈ q, ‖r‖ ≤ x a := by
  classical
  let d : BLine.Disk (K p) := ⟨0,‖l‖,zero_lt_one.trans hl,l,rfl⟩
  let i (a) : BLine.Disk (K p) := ⟨a,‖r‖,hp,r,rfl⟩
  refine ⟨⟨d,q.image i,?_,?_⟩,?_⟩
  · simpa [i,d,hr.le.trans hl.le] using fun a ha => (h.bound a ha).trans hl.le
  · intro u hu v hv ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact hr.le.trans_eq (h.sep ha hb (ne ∘ congrArg _)).symm
  · simp [BLine.Box.set,d,i]

private lemma in_box (h : Separated q T₀) {b : BLine.Box (K p)} {l r : ℝ}
    (hl : 1 < l) (hr : r < 1)
    (hb : ∀ x, x ∈ b.set ↔ x 0 ≤ l ∧ ∀ a ∈ q, r ≤ x a)
    {x} (hx : ∏ a ∈ q, (x : BLine (K p)) a ∈ Ioo r (l^q.card)) : x ∈ interior b.set := by
  have cont : Continuous (fun y : BLine (K p) => ∏ a ∈ q, y a) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(cont.tendsto x) (isOpen_Ioo.mem_nhds hx)] with y hy
  refine (hb _).mpr ⟨prod_le_outer h hl.le hy.2.le, fun a ha => ?_⟩
  by_contra! hn
  have : r < ∏ a ∈ q, y a := hy.1
  rw [h.prod_inner ha (hn.trans hr)] at this
  exact hn.not_ge this.le

private lemma compare (h : Separated q T₀) (hl : 0 < L) (hr : 0 < R)
    (X : Sheet p) (T : X.A) (t : X.Pt) (he : t T = T₀)
    {m : ℝ} (hm : R < m)
    (cov : ∀ x : Berk X.A, ∏ a ∈ q, line (K p) T x a ∈
      Icc (Real.exp (-m)) (Real.exp (q.card*L)) → Covered (K p) x)

    {v : X.Pt → ℝ} (hv : WPSHOn {x : Berk X.A | Covered (K p) x} (-v))
    {θ lo hi : ℝ} (ht : θ ∈ Ioo 0 1) (eq : (1 - θ)*(q.card * L) = θ*R)
    (left : ∀ᶠ r in 𝓝[>] (-(q.card * L : ℝ)), ∀ s : X.Pt,
      ∏ a ∈ q, ‖s T - a‖ = Real.exp (-r) → lo ≤ v s)
    (right : ∀ᶠ r in 𝓝[>] R, ∀ s : X.Pt,
      ∏ a ∈ q, ‖s T - a‖ = Real.exp (-r) → hi ≤ v s) :
    (1-θ)*lo + θ*hi ≤ v t := by
  let P := ∏ a ∈ q, (T - algebraMap (K p) X.A a)
  have ep (s : X.Pt) : ∏ a ∈ q, BLine.pt (s T) a = ‖s P‖ := by
    simp [P,map_prod,norm_prod,dist_eq_norm]
  have neg : -(q.card * L : ℝ) < 0 := neg_neg_of_pos (mul_pos (by exact_mod_cast h.nonempty.card_pos) hl)
  refine WPSHOn.radial (u := v) (X := P) (d := 0) ?_ (neg.trans hr) hm ?_ ?_ ht t ?_
  · refine hv.mono fun x hx => cov x ?_
    simp only [mem_ofPred,zero_sub,neg_neg,P,map_prod] at hx
    exact hx
  · filter_upwards [left] with r e s hs
    exact e s (by simpa only [BLine.pt_apply,dist_eq_norm,zero_sub] using (ep s).trans hs)
  · filter_upwards [right] with r e s hs
    exact e s (by simpa only [BLine.pt_apply,dist_eq_norm,zero_sub] using (ep s).trans hs)
  · rw [mul_neg,eq,neg_add_cancel,sub_zero,Real.exp_zero,← ep,he]
    exact Finset.prod_eq_one (fun a ha => by simpa only [BLine.pt_apply,dist_eq_norm] using h.apart a ha)

theorem sun (h : Separated q T₀)
    (hl : 0 < L) (hr : 0 < R) (hl' : L < L') (hr' : R < R') :
    Nonempty (Sun q T₀ L R L' R') := by
  obtain ⟨m,hm,hm'⟩ := exists_between hr'
  obtain ⟨l,h₁,h₂⟩ := BLine.exists_norm_between (K p) (Real.exp_pos _).le (Real.exp_lt_exp.mpr hl')
  obtain ⟨r,h₃,h₄⟩ := BLine.exists_norm_between (K p) (Real.exp_pos _).le
    (Real.exp_lt_exp.mpr (neg_lt_neg hm'))
  have l1 := (Real.one_lt_exp_iff.mpr hl).trans h₁
  have r1 := h₄.trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hr.trans hm)))
  obtain ⟨b,hb⟩ := make_box h l1 r1 ((Real.exp_pos _).trans h₃)
  obtain ⟨A,T,g,cv⟩ := exists_box_curve b
  have start : BLine.pt T₀ ∈ b.set := (hb _).mpr
    ⟨by simpa using h.start.trans l1.le, fun a ha => by rw [BLine.pt_apply,dist_eq_norm,h.apart a ha]; exact r1.le⟩
  let t := g.point T₀
  let : Nontrivial A := t.domain_nontrivial
  have te : t T = T₀ := g.point_apply start
  have pt (s : A →ₐ[K p] K p) : BLine.pt (s T) ∈ b.set := by
    rw [← line_pt]; exact g.mem _
  refine ⟨⟨h,hl,hr, Sheet.of A,cv,T,t,te, ?_, ?_, ?_⟩⟩

  · intro s
    simpa using ((hb _).mp (pt s)).1.trans h₂.le
  · intro s a ha
    simpa [dist_eq_norm] using h₃.le.trans (((hb _).mp (pt s)).2 a ha)
  · intro v hv θ lo hi ht e left right
    refine compare h hl hr (Sheet.of A) T t te hm ?_ hv ht e left right
    intro x hx
    refine g.covered (in_box h l1 r1 hb ⟨h₄.trans_le hx.1, hx.2.trans_lt ?_⟩)
    rw [Real.exp_nat_mul]
    exact pow_lt_pow_left₀ h₁ (Real.exp_pos _).le h.nonempty.card_pos.ne'

namespace Sun

variable (g : Sun q T₀ L R L' R')

lemma chord {f err} (h : Majorant g.X f g.t err)
    {θ lo hi : ℝ} (ht : θ ∈ Ioo 0 1) (eq : (1 - θ)*(q.card * L) = θ*R)
    (left : ∀ᶠ r in 𝓝[>] (-(q.card * L : ℝ)), ∀ s : g.X.Pt,
      ∏ a ∈ q, ‖s g.T - a‖ = Real.exp (-r) → lo ≤ f s)
    (right : ∀ᶠ r in 𝓝[>] R, ∀ s : g.X.Pt,
      ∏ a ∈ q, ‖s g.T - a‖ = Real.exp (-r) → hi ≤ f s) :
    (1-θ)*lo + θ*hi ≤ f g.t + 2*err := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,below,above⟩ := h g.curve ε hε
  have := g.comparison hv ht eq
    (lo := lo-err) (hi := hi-err)
    (left.mono fun _ e s hs => (sub_le_sub_right (e s hs) _).trans (below _))
    (right.mono fun _ e s hs => (sub_le_sub_right (e s hs) _).trans (below _))
  linarith

lemma jensen {f err} (h : Majorant g.X f g.t err)
    {θ lo hi : ℝ} (ht : θ ∈ Ioo 0 1) (eq : (1 - θ)*(q.card * L) = θ*R)
    (left : ∀ s : g.X.Pt, 1 < ‖s g.T‖ → ‖s g.T‖ ≤ Real.exp L → lo ≤ f s)
    (right : ∀ (s : g.X.Pt) (a), a ∈ q → ‖s g.T - a‖ ≤ Real.exp (-R) → hi ≤ f s) :
    (1-θ)*lo + θ*hi ≤ f g.t + 2*err := by
  refine g.chord h ht eq ?_ ?_
  · have neg : -(q.card * L : ℝ) < 0 := neg_neg_of_pos
      (mul_pos (by exact_mod_cast g.nonempty.card_pos) g.lpos)
    filter_upwards [Ioo_mem_nhdsGT neg] with r hr s hs
    have e : ∏ a ∈ q, BLine.pt (s g.T) a = Real.exp (-r) := by
      simpa [dist_eq_norm] using hs
    apply left
    · simpa using prod_gt_one g.toSeparated
        ((Real.one_lt_exp_iff.mpr (neg_pos.mpr hr.2)).trans_eq e.symm)
    · have : ∏ a ∈ q, BLine.pt (s g.T) a ≤ (Real.exp L)^q.card := by
        rw [e, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith [hr.1])
      simpa using prod_le_outer g.toSeparated (Real.one_lt_exp_iff.mpr g.lpos).le this
  · filter_upwards [self_mem_nhdsWithin] with r hr s hs
    have c : ∏ a ∈ q, BLine.pt (s g.T) a ≤ Real.exp (-R) := by
      simp only [BLine.pt_apply, dist_eq_norm, hs]
      exact Real.exp_le_exp.mpr (neg_le_neg (show R < r from hr).le)
    obtain ⟨a,ha,hi⟩ := prod_lt_one (c.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos g.rpos)))
    rw [g.toSeparated.prod_inner ha hi,BLine.pt_apply,dist_eq_norm] at c
    exact right s a ha c

lemma pick {f err} (h : Majorant g.X f g.t err)
    {lo : ℝ}
    (left : ∀ s : g.X.Pt, 1 < ‖s g.T‖ → ‖s g.T‖ ≤ Real.exp L → lo ≤ f s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : g.X.Pt), (∃ a ∈ q, ‖s g.T - a‖ ≤ Real.exp (-R)) ∧
      f s - lo < (1 + R / (q.card * L)) * (f g.t - lo + 2*err) + ε := by
  by_contra! hno
  let c := 1 + R / (q.card * L)
  have nb : (0 : ℝ) < q.card * L :=
    mul_pos (by exact_mod_cast g.nonempty.card_pos) g.lpos
  have hc : 1 < c := lt_add_of_pos_right _ (div_pos g.rpos nb)
  have ht : c⁻¹ ∈ Ioo 0 1 := ⟨inv_pos_of_pos (zero_lt_one.trans hc), inv_lt_one_of_one_lt₀ hc⟩
  have he : (1 - c⁻¹) * (q.card * L) = c⁻¹ * R := by
    calc
      _ = (c⁻¹ * (c - 1)) * (q.card * L) := by
        rw [mul_sub, inv_mul_cancel₀ (zero_lt_one.trans hc).ne', mul_one]
      _ = _ := by rw [mul_assoc,show c-1 = R / _ from add_sub_cancel_left ..,div_mul_cancel₀ _ nb.ne']
  have z := g.jensen h ht he left (hi := (c * (f g.t - lo + 2*err) + ε) + lo)
    (fun s a ha hs => le_sub_iff_add_le.mp (hno s ⟨a,ha,hs⟩))
  rw [mul_add,mul_add,inv_mul_cancel_left₀ (zero_lt_one.trans hc).ne'] at z
  linarith [mul_pos ht.1 hε]

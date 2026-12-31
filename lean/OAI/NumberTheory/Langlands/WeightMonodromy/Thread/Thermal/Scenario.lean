module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Rung
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Trial
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-! # Scenario prices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

/-- One scenario of sample choices. -/
abbrev Scenario (T : Thermal K) := omega.Germ T.Sample

lemma uniform_upper {f : ∀ i, T.Sample i → EReal} {g : T.Scenario → EReal}
    (h : ∀ u : T.Scenario, Tendsto (fun i => f i (u.rep i)) omega.f (𝓝 (g u))) :
    (∃ C : ℝ, ∀ᶠ i in omega.f, ∀ w, f i w ≤ C) ↔ ∀ u, g u < ⊤ := by
  constructor
  · rintro ⟨C,hC⟩ u
    exact (le_of_tendsto (h u) (hC.mono fun _ hi => hi _)).trans_lt (EReal.coe_lt_top C)
  intro fin
  by_contra! hbad
  have (n : ℕ) : ∀ᶠ i in omega.f, ∃ w, ∀ k : ℕ, k < n → ↑k < f i w := by
    have bad := hbad n
    filter_upwards [bad] with i hi
    obtain ⟨w,e⟩ := hi
    exact ⟨w,fun k hk => lt_trans (by exact_mod_cast hk) e⟩
  obtain ⟨x,hx⟩ := omega.saturation_nat this
  obtain ⟨R,hR,_⟩ := EReal.exists_between_coe_real (fin (omega.cls x))
  obtain ⟨n,hn⟩ := exists_nat_gt R
  obtain ⟨i,e,a,b⟩ := ((UFrame.Germ.rep_cls (U := omega) x).and ((hx n).and ((h _).eventually (gt_mem_nhds hR)))).exists
  exact b.not_ge (e.symm ▸ (le_of_lt (lt_trans (by exact_mod_cast hn) a)))

lemma partner_uniform {x y : T.Raw A} {J : ℝ} {g : T.Scenario → EReal}
    (h : ∀ u : T.Scenario, Tendsto (fun i => T.price x y J i (u.rep i)) omega.f (𝓝 (g u)))
    (c : ℝ) : T.Prices x y J c ↔ ∀ u, g u = c := by
  constructor
  · intro k u
    apply tendsto_nhds_unique (h u)
    intro s hs
    exact (T.eventually_trial.mp (k hs)).mono fun _ e => e _
  intro k s hs
  apply T.eventually_trial.mpr
  refine omega.eventually_forall.mpr (fun x' => ?_)
  specialize h (omega.cls x')
  rw [k] at h
  exact ((UFrame.Germ.rep_cls (U := omega) x').and (h.eventually hs)).mono fun i ⟨e,a⟩ => e ▸ a

/-- From raw cost units, subtracting a background. -/
def trim (i : Index) (g : ℝ) (v : EReal) : EReal :=
  v / i.s - g


section
variable (i : Index)

theorem trim_add (g h : ℝ) (v w : EReal) :
    trim i (g+h) (v+w) = trim i g v + trim i h w := by
  change (v+w) / i.s + -(↑(g+h) : EReal) = _
  rw [← EReal.coe_neg, neg_add, EReal.coe_add, EReal.coe_neg, EReal.coe_neg,
    EReal.add_div_of_nonneg_right (by simpa using i.s_pos.le),add_add_add_comm]
  rfl

theorem trim_mul (g : ℝ) (v : EReal) {a : ℝ} (ha : 0 ≤ a) :
    trim i (a*g) (a*v) = a * trim i g v := by
  change _ / _ + -(↑(a*g) : EReal) = a * (_ + -↑g)
  rw [EReal.left_distrib_of_nonneg_of_ne_top (by simpa) (by simp), ← EReal.coe_neg,
      ← EReal.coe_neg, ←mul_neg, EReal.coe_mul]
  exact congrArg (· + _) (mul_assoc ..)

theorem trim_mono (g : ℝ) : Monotone (trim i g) := by
  intro v w h
  unfold trim
  have hp : 0 ≤ (i.s : EReal) := by simpa using i.s_pos.le
  apply add_le_add_left
  gcongr

theorem trim_real (g h : ℝ) : trim i g h = ↑(h / i.s - g) := by
  rw [EReal.coe_sub,EReal.coe_div]; rfl

theorem trim_shift (g : ℝ) (v : EReal) (a : ℝ) :
    trim i g (v + ↑(i.s*a)) = trim i g v + ↑a := by
  simpa only [add_zero,trim_real,sub_zero,mul_div_cancel_left₀ _ i.s_pos.ne'] using
    trim_add i g 0 v ↑(i.s*a)

end

theorem tendsto_add_real {α : Type} {l : Filter α} {f : α → EReal} {g : α → ℝ}
    {a : EReal} {b : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i + (g i : EReal)) l (𝓝 (a + b)) :=
  (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

theorem tends_sum {α : Type} {l : Filter α} {f g : α → EReal}
    {a b : EReal} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (ha : a < ⊤) (hb : b < ⊤) :
    Tendsto (fun i => f i + g i) l (𝓝 (a + b)) :=
  (EReal.continuousAt_add (.inl ha.ne) (.inr hb.ne)).tendsto.comp (hf.prodMk_nhds hg)

/-- Log background. -/
def bg (A : Row Wires) (i : Index) := LogGrade.repr A.grade i.n

lemma bg_eq (h : A.Same B) (i : Index) : bg A i = bg B i := by
  rw [bg,bg,(show A.grade = B.grade from h)]

lemma bg_card (A : Row Wires) :
    ∀ᶠ i in omega.f, logCard (A.Raw i.n) = bg A i + Real.log A.dim :=
  tendsto_n.eventually A.raw_logCard

namespace Scenario

variable (a : T.Scenario)

/-- Down/up sheets and price in a scenario. -/
abbrev dn (x : T.Raw A) (i : Index) := x.dn i (T.tag i (a.rep i))
abbrev up (x : T.Raw A) (i : Index) := x.up i (T.tag i (a.rep i))
abbrev p (i : Index) := T.p i (a.rep i)
abbrev τ (i : Index) := T.τ i (a.rep i)
lemma law (i : Index) : (a.p i).MetricLaw (a.τ i) := T.law ..
lemma side (i : Index) : (a.τ i).side = 0 := T.side ..

set_option backward.isDefEq.respectTransparency.types false in
def v (x : T.Raw A) (f : Mor A.obj B.obj) (y : T.Raw B) (J : ℝ) (i : Index) : EReal :=
  trim i (J * bg A i) <| (a.p i).cost
    (rung (i.s * J) (a.dn x i) (f.wireOver K i.n) (a.up y i))

def V (x : T.Raw A) (f : Mor A.obj B.obj) (y : T.Raw B) (J : ℝ) : EReal :=
  limUnder omega.f (a.v x f y J)

lemma tends (x : T.Raw A) (f : Mor A.obj B.obj) (y : T.Raw B) (J : ℝ) :
    Tendsto (a.v x f y J) omega.f (𝓝 (a.V x f y J)) :=
  (omega.ultra.map (a.v x f y J)).le_nhds_lim

def q (x y : T.Raw A) (J : ℝ) : EReal :=
  a.V x (aid _) y J + ↑(-(J * Real.log A.dim))

lemma tends_q (x y : T.Raw A) (J : ℝ) :
    Tendsto (fun i => T.price x y J i (a.rep i)) omega.f (𝓝 (a.q x y J)) := by
  apply (tendsto_add_real (a.tends x (aid _) y J) tendsto_const_nhds).congr'
  filter_upwards [bg_card A, over_aid K A.obj] with i hi ho
  rw [v,ho,rung_one,price,hi,mul_add]
  let c := (a.p i).cost (connect (i.s * J) (a.dn x i) (a.up y i))
  convert (trim_add i (J * bg A i) (J * Real.log A.dim) c 0).symm using 1
  · congr 1
    simpa only [EReal.coe_zero,zero_div,zero_sub] using
      (trim_real i (J * Real.log A.dim) 0).symm
  · rw [add_zero]; rfl

lemma recover_q (x y : T.Raw A) (J : ℝ) :
    a.q x y J + ↑(J * Real.log A.dim) = a.V x (aid _) y J := by
  rw [q,add_assoc,←EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero]

lemma q_zero (x y : T.Raw A) (J : ℝ) :
    a.q x y J = 0 ↔ a.V x (aid _) y J = ↑(J * Real.log A.dim) := by
  constructor
  · intro h; rw [←recover_q,h,zero_add]
  · intro h; rw [q,h,←EReal.coe_add,add_neg_cancel,EReal.coe_zero]

lemma q_lt_top (x y : T.Raw A) (J : ℝ) :
    a.q x y J < ⊤ ↔ a.V x (aid _) y J < ⊤ :=
  ⟨fun h => (a.recover_q x y J) ▸ EReal.add_lt_top h.ne (EReal.coe_ne_top _),
   fun h => EReal.add_lt_top h.ne (EReal.coe_ne_top _)⟩

end Scenario

lemma bounded_iff (x y : T.Raw A) :
    x.Bounded y ↔ ∀ a : T.Scenario, ∀ J : ℝ, 0 < J → a.V x (aid _) y J < ⊤ :=
  (forall₂_congr <| fun J _ =>
    (uniform_upper (fun a => Scenario.tends_q a x y J)).trans
      (forall_congr' <| fun a => a.q_lt_top x y J)).trans
    ⟨fun h _ _ k => h _ k _, fun h _ k _ => h _ _ k⟩

structure Scenario.Sane (a : T.Scenario) (x : T.Raw A) : Prop where
  self {J : ℝ} (hJ : 0 < J) : a.V x (aid _) x J = ↑(J * Real.log A.dim)
  left {J : ℝ} (hJ : 0 < J) : a.V x (aid _) (0 : T.Raw A) J < ⊤
  right {J : ℝ} (hJ : 0 < J) : a.V (0 : T.Raw A) (aid _) x J < ⊤

lemma prices_self_iff (x : T.Raw A) (J : ℝ) :
    T.Prices x x J 0 ↔ ∀ a : T.Scenario, a.V x (aid _) x J = ↑(J * Real.log A.dim) := by
  rw [partner_uniform (fun a => Scenario.tends_q a x x J), EReal.coe_zero]
  exact forall_congr' (fun a => a.q_zero x x J)

lemma Raw.Good.sane {x : T.Raw A} (hx : x.Good) (a : T.Scenario) : a.Sane x where
  self hJ := (prices_self_iff ..).mp (hx.prices_self hJ) a
  left hJ := (bounded_iff ..).mp hx.bounded_dn a _ hJ
  right hJ := (bounded_iff ..).mp hx.bounded_up a _ hJ

lemma good_of_sane {x : T.Raw A} (hs : x.Supported)
    (h : ∀ a : T.Scenario, a.Sane x) : x.Good where
  supported := hs
  partner J hJ := by
    have t := (prices_self_iff x J).mpr (fun a => (h a).self hJ)
    simpa only [prices_iff,zero_sub,zero_add] using t
  bounded_dn := (bounded_iff ..).mpr (fun a _ hJ => (h a).left hJ)
  bounded_up := (bounded_iff ..).mpr (fun a _ hJ => (h a).right hJ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

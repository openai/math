module

public import OAI.NumberTheory.RankCircuits.Aero.Mist
public import OAI.NumberTheory.RankCircuits.Aero.Ticket

/-! # Warm fares -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

abbrev State (S : Scene) := PF.State S (NormedField.toAbsoluteValue ℂ) false 1

abbrev Rep (S : Scene) := PF.Rep S (NormedField.toAbsoluteValue ℂ) false 1

abbrev mk (i : State S) := plain i.price

variable (p : Rep S) (i : State S)


lemma pos : 0 < (i.t:ℝ) := by exact_mod_cast i.pos

lemma kn : 0 ≤ (mk i).k := one_div_nonneg.mpr (pos _).le


def glow (x : ℝ) : ℂ := Real.exp x

@[simp] lemma glow_zero : glow 0 = 1 := by simp [glow]

@[simp] lemma norm_glow (x) : ‖glow x‖ = Real.exp x := by
  rw [glow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

lemma glow_mul (x y) : glow x * glow y = glow (x+y) := by
  rw [glow,glow,glow,Real.exp_add,Complex.ofReal_mul]


def tail (a D : ℝ) (f : ℝ → ℝ) (t : ℝ) (j : ℕ) :=
  glow (-D*a*j + t*f (j/t))

def tails (a D : ℝ) (f : ℝ → ℝ) (r t : ℝ) (j : Segment (r*t)) :=
  tail a D f t j.val

lemma log_glow (e) :
    scaleBot (mk i).k (logBot ((mk i).v (glow e))) = ↑(e / i.t) := by
  change scaleBot (1 / i.t) (logBot ‖glow e‖) = _
  rw [norm_glow,logBot,ite_eq_right (Real.exp_pos _).ne',Real.log_exp,scaleBot_coe]
  congr 1; ring


variable {a D r ε x y : ℝ} {f : ℝ → ℝ}


lemma fare_bill {u v : S.Site} {d c : ℝ} (hd : 0 < d)
    (h : (mk i).q.dist u v = d)
    (hb : d * Real.log (pool a D f r i.t d) ≤ c) :
    Fare (mk i) u v (tails a D f r i.t) c := by
  apply fare_soft
  rw [soft,h,ite_eq_right hd.ne']
  simp_rw [tails,tail,log_glow,scaleBot_coe,expBot_coe]
  have ht := pos i
  simp_rw [show ∀ x : ℝ,
    d⁻¹ * ((-D*a*x + i.t*f (x / i.t)) / i.t) = raw a D f (x / i.t) / d by
      intro; unfold raw; field_simp]
  rw [← pool]
  rw [logBot,ite_eq_right (by unfold pool; positivity),scaleBot_coe]
  exact WithBot.coe_le_coe.mpr hb

def charge (a D : ℝ) (f : ℝ → ℝ) (r t : ℝ) :=
  if r = 0 then f 0 else D * span a t + shift a f D

lemma fare_limit (h : MistOK a f D) (hr : 0 ≤ r) (hε : 0 < ε) (hD : dist x y = D) :
    ∀ᶠ i in p.f,
      Fare (mk i) (S.core x) (S.core y) (tails a D f r i.t) (charge a D f r i.t + ε) := by
  subst D
  have hd := p.good.step (.core x y)
  filter_upwards [hd.eventually_const_lt h.2.1,
    mist_log h hr hε (high p) hd (p.good.core_fast x y)] with i hi hm
  apply fare_bill i hi rfl
  unfold charge
  split
  · subst r
    rw [pool_zero _ _ hi]
    exact le_add_of_nonneg_right hε.le
  exact hm

section
variable {R : Type} {P : Market R L} {u v w u' v' : Ledger P α} {c d : ℝ}

def Pay (u : Ledger P α) (c : ℝ) (v : Ledger P α) : Prop :=
  u ≤ v + coin c

lemma Pay.le (h : Pay u c v) : u ≤ v + coin c := h

lemma Pay.budget (h : Pay u c v) (g : c ≤ d) : Pay u d v :=
  h.le.trans (add_le_add le_rfl (coin_mono g))

lemma Pay.sub (h : Pay u c v) (g : w ≤ u) : Pay w c v := g.trans h

lemma Pay.over (h : Pay u c v) (g : v ≤ w) : Pay u c w :=
  h.le.trans (add_le_add g le_rfl)

lemma Pay.trans (h : Pay u c v) (g : Pay v d w) : Pay u (c+d) w := by
  rw [Pay,add_comm c,map_add,← add_assoc]
  exact h.over g

lemma Pay.add (h : Pay u c v) (g : Pay u' d v') :
    Pay (u+u') (c+d) (v+v') := by
  rw [Pay,map_add,add_add_add_comm v v']
  exact add_le_add h g

lemma Pay.before (h : Pay u c v) (w) : Pay (w+u) c (w+v) := by
  rw [Pay,add_assoc]
  exact add_le_add le_rfl h

lemma Pay.after (h : Pay u c v) (w) : Pay (u+w) c (v+w) := by
  rw [add_comm, add_comm v]
  exact h.before w

lemma Pay.use (h : Pay u c v) (g : Hand w v) : Pay (w+u) c w :=
  g.pay h

lemma Pay.adjust (h : Pay u c v) (d) : Pay (u + coin d) (c+d) v := by
  rw [Pay,map_add,← add_assoc]
  exact add_le_add h le_rfl

lemma Pay.repeatBy (h : Pay u c v) (n : ℕ) :
    Pay (repeatBy (Fin n) u) (n*c) (repeatBy (Fin n) v) := by
  have := repeatBy_le (I:=Fin n) h.le
  simpa [Pay] using this

lemma pay_sum {I : Type} [Fintype I] {u v : I → Ledger P α} {c : I → ℝ}
    (h : ∀ j, Pay (u j) (c j) (v j)) :
    Pay (∑ j, u j) (∑ j, c j) (∑ j, v j) := by
  rw [Pay,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h j
end


/-- Sufficient local volume budget. -/
def Vent (X : Type) (u : α → β) (t ε : ℝ) : Prop :=
  (mass (Set.range u) + mass X) / t ≤ ε

lemma vent (X : ℝ → Type) (h : Tendsto (fun t => mass (X t) / t) atTop (𝓝 0))
    (u : α → β) (hε : 0 < ε) :
    ∀ᶠ i in p.f, Vent (X i.t) u i.t ε := by
  have g := ((tendsto_const_nhds (x:=mass (Set.range u))).div_atTop tendsto_id).add h
  rw [add_zero] at g
  filter_upwards [(g.comp (high p)).eventually_le_const hε] with i hi
  rw [Vent,add_div]; exact hi

abbrev Seat (r t : ℝ) := Segment (r*t)

abbrev Row (r t : ℝ) := Seat r t × Seat r t

lemma row_limit (hr : 0 ≤ r) :
    Tendsto (fun t => mass (Row r t) / t) atTop (𝓝 0) := by
  simpa [add_div] using (seg_limit hr).add (seg_limit hr)

lemma rows_limit {I : Type} [Fintype I] {r : I → ℝ} (hr : ∀ j, 0 ≤ r j) :
    Tendsto (fun t => mass (∀ j, Row (r j) t) / t) atTop (𝓝 0) := by
  simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ fun j _ => row_limit (hr j)


lemma singleton (q : S.Site) :
    (mk i).q.width {q} = 1 / i.t :=
  i.price.width_singleton_arch (by change ‖(2:ℂ)‖ = _; norm_num) q


variable {i} [Finite α] [Nonempty α]

lemma Vent.post {X : Type} [Finite X] [Nonempty X] {u : α → β}
    (h : Vent X u i.t ε) (q : S.Site) (A : α → X → ℂ) {c : ℝ}
    (hu : ∀ x y, u x = u y → A x = A y)
    (hb : ∀ x j, ‖A x j‖ ≤ Real.exp (i.t*c)) :
    Pay (kiosk (mk i) q A) (c + ε) (stamp (mk i) q u) := by
  refine Pay.budget (kiosk_via (kn i) q A u hu hb) ?_
  rw [QPrice.dist_eq, Finset.pair_eq_singleton,singleton,one_div,inv_mul_eq_div]

  rw [show (mk i).k = 1 / i.t from rfl, one_div,inv_mul_cancel_left₀ (pos i).ne']
  exact add_le_add le_rfl h


lemma Vent.beam {u : α → β}
    (h : Vent (Row r i.t) u i.t ε) (q : S.Site)
    (A : α → Seat r i.t → Seat r i.t → ℂ) {c : ℝ}
    (hu : ∀ x y, u x = u y → A x = A y)
    (hb : ∀ x j k, ‖A x j k‖ ≤ Real.exp (i.t*c)) :
    Pay (beam (mk i) q q A) (c + ε) (stamp (mk i) q u) := by
  rw [beam_kiosk]
  exact h.post q _ (fun x y e => by rw [hu _ _ e]) (fun _ _ => hb ..)


lemma transfer (u : α → β) (hD : dist x y = D) (hε : 0 < ε) :
    ∀ᶠ i in p.f, Pay (stamp (mk i) (S.core y) u) (D * rangeLog u + ε)
      (stamp (mk i) (S.core x) u) := by
  subst D
  filter_upwards [((p.good.step (.core x y)).mul_const (rangeLog u)).eventually_le_const
    ((lt_add_iff_pos_right _).mpr hε)] with i h
  exact Pay.budget (stamp_move ..) h


lemma hub (hε : 0 < ε) :
    ∀ᶠ i in p.f, cost (stamp (mk i) 0 (@id α)) ≤ ε := by
  filter_upwards [((tendsto_const_nhds (x:=mass α)).div_atTop (high p)).eventually_le_const hε]
    with i h
  rw [cost_stamp,singleton,one_div,inv_mul_eq_div]
  exact EReal.coe_le_coe_iff.mpr h

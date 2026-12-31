module

public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exponent–dominance recursion: mathematical part

Arithmetic helper for EF.

We work by contradiction to a claimed eventual estimate. Pass to bad
parameters along a sequence, work with hyperreal numbers. To certify
`x ≤ y`, we often bound `x ≤ 2^p` (`Up`), `2^q ≤ y` (`Lo`), and prove
`p ≤ q` recursively. Turns products into sums. To compare sums, we
cancel matching terms and try to compare remaining summands pairwise
with a large gap (`Dom`). For this too we can work recursively,
passing to exponents. Here we ask for an additive gap (`Gap`), which
means we can tolerate some imprecision in exponents (`SoftUp`,
`SoftLo`).

Additive gap is set relative to a positive unlimited γ, much smaller
than the scales we really care about (γ = iterated log). Soft bounds
have o(γ) error budget. In particular γ has soft exponent bounds 0,
terminating the otherwise infinite chain of iterated logs.
-/

@[expose] public section
noncomputable section

namespace OAI.Tactic.Langlands.Grows

open Filter Hyperreal

def exp : ℝ* → ℝ* := Germ.map (fun x : ℝ => (2:ℝ) ^ x)
def log : ℝ* → ℝ* := Germ.map (Real.logb 2)

variable {x y z w g p q : ℝ*}

lemma seq_eq (u v : ℕ → ℝ) :
    ofSeq u = ofSeq v ↔ ∀ᶠ i in hyperfilter ℕ, u i = v i :=
  Germ.coe_eq

lemma exp_coe (a : ℝ) : exp a = ofReal ((2:ℝ) ^ a) := rfl

lemma exp_zero : exp 0 = 1 := by simpa using exp_coe 0
lemma exp_one : exp 1 = 2 := by simpa using exp_coe 1

lemma exp_pos (x : ℝ*) : 0 < exp x := by
  obtain ⟨u, rfl⟩ := ofSeq_surjective x
  exact (ofSeq_lt_ofSeq (f := fun _ => 0) (g := fun i => (2:ℝ) ^ u i)).2
    (.of_forall (fun _ => by positivity))

lemma exp_le : exp x ≤ exp y ↔ x ≤ y := by
  obtain ⟨u, rfl⟩ := ofSeq_surjective x
  obtain ⟨v, rfl⟩ := ofSeq_surjective y
  change ofSeq (fun i => (2:ℝ) ^ u i) ≤ ofSeq (fun i => (2:ℝ) ^ v i) ↔ _
  rw [ofSeq_le_ofSeq, ofSeq_le_ofSeq]
  simp only [Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)]

lemma exp_add (x y : ℝ*) : exp (x+y) = exp x * exp y := by
  obtain ⟨u, rfl⟩ := ofSeq_surjective x
  obtain ⟨v, rfl⟩ := ofSeq_surjective y
  exact (seq_eq (fun i => (2:ℝ) ^ (u i + v i)) (fun i => (2:ℝ) ^ u i * (2:ℝ) ^ v i)).2
    (.of_forall (fun _ => Real.rpow_add (by norm_num) _ _))

lemma exp_log (hx : 0 < x) : exp (log x) = x := by
  obtain ⟨u, rfl⟩ := ofSeq_surjective x
  exact (seq_eq (fun i => (2:ℝ) ^ Real.logb 2 (u i)) u).2
    (((ofSeq_lt_ofSeq (f := fun _ => 0)).mp hx).mono
      (fun _ h => Real.rpow_logb (by norm_num) (by norm_num) h))

lemma exp_tangent (x : ℝ*) : ofReal (Real.log 2) * x ≤ exp x := by
  obtain ⟨u, rfl⟩ := ofSeq_surjective x
  refine (ofSeq_le_ofSeq (f := fun i => Real.log 2 * u i) (g := fun i => (2:ℝ) ^ u i)).2
    (.of_forall (fun i => ?_))
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

def Up (x p : ℝ*) : Prop := x ≤ exp p
def Lo (x p : ℝ*) : Prop := exp p ≤ x

def High (x : ℝ*) : Prop := ∀ a : ℝ, (a : ℝ*) ≤ x
def Small (x : ℝ*) : Prop := ∃ a : ℝ, x ≤ a

/-- Weak domination. Used especially against the reference γ. -/
def Dom (x y : ℝ*) : Prop := ∀ c : ℝ, 0 < c → (c : ℝ*) * x ≤ y

def Gap (g x : ℝ*) : Prop := ¬ Dom x g

def SoftUp (g x p : ℝ*) : Prop := ∃ q, Up x q ∧ Dom (q-p) g
def SoftLo (g x p : ℝ*) : Prop := ∃ q, Lo x q ∧ Dom (p-q) g

lemma up_move (h : Up x p) (hpq : p ≤ q) : Up x q := le_trans h (exp_le.mpr hpq)
lemma lo_move (h : Lo x p) (hqp : q ≤ p) : Lo x q := le_trans (exp_le.mpr hqp) h

lemma lo_pos (h : Lo x p) : 0 < x := (exp_pos _).trans_le h

lemma up_mul (hx : Up x p) (hy : Up y q) (hy' : 0 ≤ y) : Up (x*y) (p+q) := by
  unfold Up
  rw [exp_add]
  exact mul_le_mul hx hy hy' (exp_pos p).le

lemma lo_mul (hx : Lo x p) (hy : Lo y q) : Lo (x*y) (p+q) := by
  unfold Lo
  rw [exp_add]
  exact mul_le_mul hx hy (exp_pos q).le (lo_pos hx).le

lemma High.pos (hx : High x) : 0 < x := lt_of_lt_of_le (by simp) (hx 1)

lemma small_mul (hx : Small x) (hy : Small y) (hx' : 0 ≤ x) (hy' : 0 ≤ y) : Small (x*y) := by
  obtain ⟨a, h⟩ := hx
  obtain ⟨b, k⟩ := hy
  exact ⟨a*b, mul_le_mul h k hy' (hx'.trans h)⟩

lemma small_one : Small 1 := ⟨1, le_rfl⟩

lemma high_log (hx : High x) : High (log x) := by
  intro a
  rw [← exp_le, exp_log hx.pos, exp_coe]
  exact hx _

lemma high_exp (hx : High x) : High (exp x) := by
  intro a
  let b := Real.logb 2 (max a 1)
  refine le_trans ?_ (exp_le.mpr (hx b))
  simp [exp_coe, b, Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
      (show 0 < max a 1 by positivity)]

lemma high_half (hx : High x) : High (x/2) := by
  intro a
  rw [le_div_iff₀ (by norm_num)]
  exact hx (a*2)

lemma Dom.mono (h : Dom x y) (hx : z ≤ x) (hy : y ≤ w) : Dom z w :=
  fun c hc => (mul_le_mul_of_nonneg_left hx (coe_pos.mpr hc).le).trans ((h c hc).trans hy)

lemma Dom.add (hx : Dom x z) (hy : Dom y z) : Dom (x+y) z := by
  intro c hc
  have h := hx (2*c) (by positivity)
  have t := hy (2*c) (by positivity)
  push_cast at h t
  linarith

lemma Dom.le (h : Dom x y) : x ≤ y := by simpa using h 1 one_pos

lemma dom_mul (h : Dom x y) (hz : 0 ≤ z) : Dom (z*x) (z*y) := by
  intro c hc
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h c hc) hz

lemma dom_zero (h : 0 ≤ x) : Dom 0 x := by intro c hc; simpa

lemma dom_small (hx : Small x) (hy : High y) : Dom x y := by
  obtain ⟨a, h⟩ := hx
  exact fun c hc => (mul_le_mul_of_nonneg_left h (coe_pos.mpr hc).le).trans (hy (c*a))

lemma dom_log (hx : High x) : Dom (log x) x := by
  intro c hc
  let t := log x / 2
  have ht : High t := high_half (high_log hx)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ = (↑(2*c / Real.log 2 : ℝ) : ℝ*) * (ofReal (Real.log 2) * t) := by
      push_cast
      rw [← mul_assoc, div_mul_cancel₀ _ (coe_pos.mpr hr).ne']
      dsimp [t]
      ring
    _ ≤ exp t * exp t := mul_le_mul (high_exp ht _) (exp_tangent _)
      (mul_nonneg (coe_pos.mpr hr).le ht.pos.le) (exp_pos _).le
    _ = x := by rw [← exp_add, show t+t = log x by dsimp [t]; ring, exp_log hx.pos]

lemma Gap.mono (h : Gap g x) (hle : x ≤ y) : Gap g y :=
  fun d => h (d.mono hle le_rfl)

lemma Gap.high (h : Gap g x) (hg : High g) : High x := by
  intro a
  by_contra! ha
  exact h (dom_small ⟨_, ha.le⟩ hg)

lemma gap_self (hg : High g) : Gap g g := by
  intro h
  have h := h 2 (by norm_num)
  push_cast at h
  linarith [hg.pos]

lemma gap_dom (hg : High g) (h : Dom g x) : Gap g x := (gap_self hg).mono h.le

lemma soft_up (hg : High g) (hx : Up x p) : SoftUp g x p :=
  ⟨p, hx, by simpa using dom_zero hg.pos.le⟩

lemma soft_lo (hg : High g) (hx : Lo x p) : SoftLo g x p :=
  ⟨p, hx, by simpa using dom_zero hg.pos.le⟩

lemma soft_up_mul (hx : SoftUp g x p) (hy : SoftUp g y q) (hy' : 0 ≤ y) :
    SoftUp g (x*y) (p+q) := by
  obtain ⟨p', a, h⟩ := hx
  obtain ⟨q', b, k⟩ := hy
  exact ⟨p'+q', up_mul a b hy', by rw [add_sub_add_comm]; exact h.add k⟩

lemma soft_lo_mul (hx : SoftLo g x p) (hy : SoftLo g y q) :
    SoftLo g (x*y) (p+q) := by
  obtain ⟨p', a, h⟩ := hx
  obtain ⟨q', b, k⟩ := hy
  exact ⟨p'+q', lo_mul a b, by rw [add_sub_add_comm]; exact h.add k⟩

lemma soft_up_self (hg : High g) : SoftUp g g 0 :=
  ⟨log g, (exp_log hg.pos).ge, by simpa using dom_log hg⟩

lemma up_self (hg : High g) : Up g g := up_move (exp_log hg.pos).ge (dom_log hg).le

lemma lo_high (hx : High x) : Lo x 0 := by rw [Lo, exp_zero]; exact hx 1

lemma soft_up_small (hg : High g) (hx : Small x) : SoftUp g x 0 := by
  obtain ⟨q, h, k⟩ := soft_up_self hg
  exact ⟨q, (dom_small hx hg).le.trans h, k⟩

lemma up_small (hg : High g) (hx : Small x) : Up x g :=
  (dom_small hx hg).le.trans (up_self hg)

lemma dom_soft (hg : High g) (hx : SoftUp g x p) (hy : SoftLo g y q)
    (gap : Gap g (q-p)) : Dom x y := by
  obtain ⟨p', a, h⟩ := hx
  obtain ⟨q', b, k⟩ := hy
  have gap' : Gap g (q'-p') := by
    intro d
    apply gap
    rw [show q-p = p'-p+(q-q')+(q'-p') by ring]
    exact (h.add k).add d
  intro c hc
  calc
    _ ≤ c * exp p' := mul_le_mul_of_nonneg_left a (coe_pos.mpr hc).le
    _ ≤ exp (q'-p') * exp p' :=
      mul_le_mul_of_nonneg_right (high_exp (gap'.high hg) _) (exp_pos _).le
    _ ≤ y := by rw [← exp_add, sub_add_cancel]; exact b

end OAI.Tactic.Langlands.Grows

/-!
## Sparse polynomial list certificate steps
-/

namespace OAI.Tactic.Langlands.Grows

def zero : ℝ* := 0
def one : ℝ* := 1
def plus (x y : ℝ*) := x + y
def times (x y : ℝ*) := x * y
def cons (a : ℤ) (x p : ℝ*) := a*x+p

/- Addition via merge -/

lemma add0L (x : ℝ*) : 0+x=x := zero_add _
lemma add0R (x : ℝ*) : x+0=x := add_zero _

lemma addL (a : ℤ) (x p q r : ℝ*) (h : p+q=r) :
    cons a x p + q = cons a x r := by unfold cons; rw [add_assoc, h]

lemma addR (a : ℤ) (x p q r : ℝ*) (h : p+q=r) :
    p + cons a x q = cons a x r := by unfold cons; rw [add_left_comm, h]

lemma addBoth (a b : ℤ) (x p q r : ℝ*) (h : p+q=r) :
    cons a x p + cons b x q = cons (a+b) x r := by
  unfold cons; rw [add_add_add_comm, h, Int.cast_add, add_mul]

lemma addCancel (a : ℤ) (x p q r : ℝ*) (h : p+q=r) :
    cons a x p + cons (-a) x q = r := by
  rw [addBoth _ _ _ _ _ _ h]; simp [cons]

lemma negZ : -(0:ℝ*)=0 := neg_zero

lemma negC (a : ℤ) (x p q : ℝ*) (h : -p=q) :
    -cons a x p = cons (-a) x q := by unfold cons; rw [neg_add, h, Int.cast_neg, neg_mul]

lemma subStep (p q r s : ℝ*) (h : -q=r) (k : p+r=s) :
    p-q=s := by rw [sub_eq_add_neg, h, k]

/- Monomial multiplication via merge -/

lemma mul1L (x : ℝ*) : 1*x=x := one_mul _
lemma mul1R (x : ℝ*) : x*1=x := mul_one _

lemma mulL (x p q r : ℝ*) (h : p*q=r) : x*p*q=x*r := by rw [mul_assoc, h]
lemma mulR (x p q r : ℝ*) (h : p*q=r) : p*(x*q)=x*r := by rw [mul_left_comm, h]

/- Distribution -/

lemma scale0 (a : ℤ) (x : ℝ*) : ((a:ℝ*)*x)*0=0 := mul_zero _

lemma scaleC (a b : ℤ) (x y z p q : ℝ*) (h : x*y=z) (k : (a*x)*p=q) :
    (a*x)*cons b y p = cons (a*b) z q := by
  unfold cons; rw [mul_add, mul_mul_mul_comm, h, k, Int.cast_mul]

lemma mul0L (x : ℝ*) : 0*x=0 := zero_mul _
lemma mul0R (x : ℝ*) : x*0=0 := mul_zero _

lemma mulC (a : ℤ) (x p q u v w : ℝ*) (h : (a*x)*q=u) (k : p*q=v) (l : u+v=w) :
    cons a x p * q = w := by unfold cons; rw [add_mul, h, k, l]

end OAI.Tactic.Langlands.Grows

/-!
## Polynomial sign certificate steps
-/

namespace OAI.Tactic.Langlands.Grows

lemma nn_zero : (0:ℝ*) ≤ 0 := le_rfl
lemma nn_one : (0:ℝ*) ≤ 1 := zero_le_one
lemma nn_mul (x y : ℝ*) : 0 ≤ x → 0 ≤ y → 0 ≤ x*y := mul_nonneg

lemma le_refl' (x : ℝ*) : x ≤ x := le_rfl
lemma le_step (x y z : ℝ*) : x ≤ y → y ≤ z → x ≤ z := le_trans

lemma gap_step (g x y : ℝ*) : Gap g x → x ≤ y → Gap g y := Gap.mono
lemma dom_step (x y z : ℝ*) (h : Dom x y) : y ≤ z → Dom x z := h.mono le_rfl

def posInt (a : ℕ) : ℤ := Int.ofNat (a+1)
lemma posInt_one (a : ℕ) : (1:ℝ*) ≤ (posInt a : ℝ*) := by simp [posInt]
lemma posInt_nn (a : ℕ) : (0:ℝ*) ≤ (posInt a : ℝ*) := zero_le_one.trans (posInt_one a)

lemma part_tail (a : ℕ) (x p : ℝ*) (hx : 0 ≤ x) : p ≤ cons (posInt a) x p :=
  le_add_of_nonneg_left (mul_nonneg (posInt_nn a) hx)

lemma part_head (a : ℕ) (x p : ℝ*) (hx : 0 ≤ x) (hp : 0 ≤ p) : x ≤ cons (posInt a) x p :=
  (le_mul_of_one_le_left hx (posInt_one a)).trans (le_add_of_nonneg_right hp)

lemma deficit_base (b : ℝ*) (hb : 0 ≤ b) : Dom (0-0) b := by rw [sub_zero]; exact dom_zero hb

lemma deficit_pos (a : ℤ) (x p q b : ℝ*) (h : Dom (q-p) b) :
    Dom (cons a x q-cons a x p) b := by simpa [cons]

lemma deficit_neg (a : ℕ) (x p q b : ℝ*) (hx : Dom x b) (h : Dom (q-p) b) :
    Dom (q-cons (-(posInt a)) x p) b := by
  rw [show q-cons (-(posInt a)) x p = (posInt a)*x+(q-p) by unfold cons; rw [Int.cast_neg]; ring]
  refine Dom.add (fun c hc => ?_) h
  have ha : 0 < (posInt a : ℝ) := by simp [posInt]; positivity
  rw [← mul_assoc]
  have hr : ((posInt a : ℝ) : ℝ*) = (posInt a : ℝ*) :=
    map_intCast Hyperreal.coeRingHom _
  simpa [hr] using hx (c*posInt a) (mul_pos hc ha)

lemma deficit_nn (p b : ℝ*) (h : Dom (b-p) b) : 0 ≤ p := by linarith [h.le]

lemma deficit_gap (g p b : ℝ*) (h : Dom (b-p) b) (hb : Gap g b) : Gap g p := by
  intro d
  have u := h 2 (by norm_num)
  push_cast at u
  exact hb ((d.add d).mono (by linarith) le_rfl)

lemma sub_nn (x y z : ℝ*) (e : y-x=z) (h : 0 ≤ z) : x ≤ y := sub_nonneg.mp (e.symm ▸ h)
lemma sub_gap (g x y z : ℝ*) (e : y-x=z) (h : Gap g z) : Gap g (y-x) := e.symm ▸ h

lemma dcancel (x y r s t : ℝ*) (e : t*r=x) (e' : t*s=y) (ht : 0 ≤ t)
    (h : Dom r s) : Dom x y := by subst x y; exact dom_mul h ht

lemma replace_pos (a : ℕ) (x r v w p q t u : ℝ*)
    (ex : r*v=x) (hr : 0 ≤ r) (h : w ≤ v) (hp : q ≤ p)
    (ht : ((posInt a)*r)*w=t) (hu : t+q=u) : u ≤ cons (posInt a) x p := by
  subst x t u
  unfold cons
  rw [mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr)
    (posInt_nn _)) hp

lemma replace_neg (a : ℕ) (x r v w p q t u : ℝ*)
    (ex : r*v=x) (hr : 0 ≤ r) (h : v ≤ w) (hp : q ≤ p)
    (ht : ((-(posInt a):ℤ)*r)*w=t) (hu : t+q=u) :
    u ≤ cons (-(posInt a)) x p := by
  subst x t u
  unfold cons
  rw [mul_assoc, Int.cast_neg]
  exact add_le_add (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left h hr)
    (neg_nonpos.mpr (posInt_nn _))) hp

lemma replace_no (a : ℤ) (x p q u : ℝ*) (hp : q ≤ p)
    (hu : cons a x 0+q=u) : u ≤ cons a x p := by
  subst u
  simpa [cons]

-- cancel factor cert Mon.mul r singleton produces r*(v*1)=x
lemma factor_cert (r v x : ℝ*) (h : r*(v*1)=x) : r*v=x := by simpa using h

lemma combineUp (x y p q r : ℝ*) (hx : Up x p) (hy : Up y q) (e : p+q=r)
    (hy' : 0 ≤ y) :
    Up (x*y) r := e ▸ up_mul hx hy hy'

lemma combineLo (x y p q r : ℝ*) (hx : Lo x p) (hy : Lo y q) (e : p+q=r) :
    Lo (x*y) r := e ▸ lo_mul hx hy

lemma combineSoftUp (g x y p q r : ℝ*) (hx : SoftUp g x p) (hy : SoftUp g y q) (e : p+q=r)
    (hy' : 0 ≤ y) :
    SoftUp g (x*y) r := e ▸ soft_up_mul hx hy hy'

lemma combineSoftLo (g x y p q r : ℝ*) (hx : SoftLo g x p) (hy : SoftLo g y q) (e : p+q=r) :
    SoftLo g (x*y) r := e ▸ soft_lo_mul hx hy

lemma oneUp : Up 1 0 := exp_zero.ge
lemma oneLo : Lo 1 0 := exp_zero.le

lemma dom_terminal (g x : ℝ*) (hg : High g) (hx : Small x) : Dom x (g*1) := by
  rw [mul_one]; exact dom_small hx hg

lemma gap_terminal (g : ℝ*) (hg : High g) : Gap g (g*1) := by
  rw [mul_one]; exact gap_self hg

lemma gap_monom (g x p : ℝ*) (hg : High g) (hx : SoftLo g x p) (hp : Gap g p) :
    Gap g x :=
  gap_dom hg (dom_soft hg (soft_up_self hg) hx (by simpa))

/-! Exact ratio rewriting -/

def Two (i : ℕ) : ℤ := Int.ofNat (2^i)

lemma exp_nat (i : ℕ) : exp i = (Two i : ℝ*) := by
  simp [Two]
  induction i with
  | zero => simp [exp_zero]
  | succ i ih => rw [Nat.cast_succ, exp_add, ih, exp_one, pow_succ]

lemma ratio_zero (p q : ℝ*) (e : q-p=0) : q-p=((0:ℕ):ℝ*)-((0:ℕ):ℝ*) := by rw [e, sub_self]

lemma ratio_const (i j : ℕ) (p q : ℝ*) (e : q-p=cons ((i:ℤ)-j) 1 0) :
    q-p=(i:ℝ*)-j := by simp [e, cons]

lemma ratio_cert (i j : ℕ) (x y p q : ℝ*) (u : Up x p) (l : Lo y q)
    (e : q-p=(i:ℝ*)-j) : (Two i)*x ≤ (Two j)*y := by
  rw [← exp_nat, ← exp_nat]
  apply (mul_le_mul_of_nonneg_left u (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left l (exp_pos _).le)
  rw [← exp_add, ← exp_add, exp_le]
  linarith

lemma ratio_cancel (i j : ℕ) (x y r s t : ℝ*) (e : t*r=x) (e' : t*s=y) (ht : 0 ≤ t)
    (h : (Two i)*r ≤ (Two j)*s) : (Two i)*x ≤ (Two j)*y := by
  rw [← e, ← e', mul_left_comm, mul_left_comm _ t s]
  exact mul_le_mul_of_nonneg_left h ht

lemma ratio_change (i j a : ℕ) (p x y r s q : ℝ*) (h : (Two i)*x ≤ (Two j)*y)
    (hr : ((Two i)*1)*p=r)
    (hs : r+cons ((a:ℤ)*Two i) x 0=s)
    (hq : s+cons (-((a:ℤ)*Two j)) y 0=q) :
    q ≤ (Two i)*p := by
  subst r s q
  simp only [cons, Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_one, neg_mul, add_zero, mul_assoc]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ*) a)]

lemma ratio_nn (i : ℕ) (p q : ℝ*) (h : q ≤ (Two i)*p) (hq : 0 ≤ q) : 0 ≤ p := by
  rw [← exp_nat] at h
  exact nonneg_of_mul_nonneg_right (hq.trans h) (exp_pos _)

lemma ratio_gap (i : ℕ) (g p q : ℝ*) (h : q ≤ (Two i)*p) (hq : Gap g q) : Gap g p := by
  intro d
  apply hq.mono h
  intro c hc
  rw [← mul_assoc]
  have hp : 0 < (Two i : ℝ) := by simp [Two]
  have hr : ((Two i : ℝ) : ℝ*) = (Two i : ℝ*) := map_intCast Hyperreal.coeRingHom _
  simpa [hr] using d (c * Two i) (mul_pos hc hp)

end OAI.Tactic.Langlands.Grows

/-!
## Sequences of natural numbers. Interpretation of sizes in hyperreals.
-/

namespace OAI.Tactic.Langlands.Grows

open Filter Hyperreal

abbrev N := ℕ → ℕ

def val (x : N) : ℝ* := ofSeq fun i => (x i : ℝ)
def U : Filter ℕ := hyperfilter ℕ

def lit (n : ℕ) : N := fun _ => n
def addN (x y : N) : N := fun i => x i+y i
def mulN (x y : N) : N := fun i => x i*y i
def powN (x y : N) : N := fun i => x i^y i
def subN (x y : N) : N := fun i => x i-y i
def divN (x y : N) : N := fun i => x i/y i
def minN (x y : N) : N := fun i => min (x i) (y i)
def maxN (x y : N) : N := fun i => max (x i) (y i)
-- both floor and ceiling base-two logs
def logOp (c : Bool) := if c then Nat.clog 2 else Nat.log 2
def logN (c : Bool) (x : N) : N := fun i => logOp c (x i)

def Dy (x : N) := ∀ᶠ i in U, ∃ k : ℕ, x i = 2^k
def Dvd (x y : N) := ∀ᶠ i in U, x i ∣ y i

lemma val_lit (n : ℕ) : val (lit n) = (n : ℝ*) :=
  map_natCast Hyperreal.coeRingHom _

lemma lit_small (n : ℕ) : Small (val (lit n)) := ⟨n, le_rfl⟩

lemma val_zero : val (lit 0) = 0 := by rw [val_lit, Nat.cast_zero]

lemma val_one : val (lit 1) = 1 := by rw [val_lit, Nat.cast_one]

lemma val_eq {x y : N} : val x = val y ↔ ∀ᶠ i in U, x i = y i := by
  simp [val, seq_eq, U]

lemma val_le {x y : N} : val x ≤ val y ↔ ∀ᶠ i in U, x i ≤ y i := by
  simp [val, ofSeq_le_ofSeq, U]

lemma val_lt {x y : N} : val x < val y ↔ ∀ᶠ i in U, x i < y i := by
  simp [val, ofSeq_lt_ofSeq, U]

lemma val_nn (x : N) : 0 ≤ val x := by
  rw [← val_zero, val_le]; exact .of_forall (fun _ => Nat.zero_le _)

lemma val_add (x y : N) : val (addN x y) = val x+val y :=
  (seq_eq _ (fun i => (x i:ℝ)+y i)).2 (.of_forall (fun _ => Nat.cast_add ..))

lemma val_mul (x y : N) : val (mulN x y) = val x*val y :=
  (seq_eq _ (fun i => (x i:ℝ)*y i)).2 (.of_forall (fun _ => Nat.cast_mul ..))

lemma val_sub_le (x y : N) : val (subN x y) ≤ val x :=
  val_le.mpr (.of_forall (fun _ => Nat.sub_le ..))

lemma val_sub_ge (x y : N) : val x-val y ≤ val (subN x y) := by
  rw [sub_le_iff_le_add, ← val_add, val_le]
  exact .of_forall (fun i => by dsimp [addN, subN]; omega)

lemma val_sub (x y : N) (h : val y ≤ val x) : val (subN x y) = val x-val y := by
  rw [eq_sub_iff_add_eq, ← val_add, val_eq]
  exact (val_le.mp h).mono (fun _ => Nat.sub_add_cancel)

lemma val_sub_zero (x y : N) (h : val x ≤ val y) : val (subN x y) = 0 := by
  rw [← val_zero, val_eq]
  exact (val_le.mp h).mono (fun _ => Nat.sub_eq_zero_of_le)

lemma pow_up (x y : N) (p : ℝ*) (hx : Up (val x) p) :
    Up (val (powN x y)) (p*val y) := by
  obtain ⟨v, rfl⟩ := ofSeq_surjective p
  have h : ∀ᶠ i in U, (x i:ℝ) ≤ (2:ℝ)^(v i) :=
    (ofSeq_le_ofSeq (g := fun i => (2:ℝ)^v i)).mp hx
  change val _ ≤ ofSeq (fun i => (2:ℝ)^(v i * (y i:ℝ)))
  apply ofSeq_le_ofSeq.mpr
  apply h.mono
  intro i hi
  dsimp [powN]
  rw [Real.rpow_mul_natCast (by norm_num), Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hi _

lemma pow_lo (x y : N) (p : ℝ*) (hx : Lo (val x) p) :
    Lo (val (powN x y)) (p*val y) := by
  obtain ⟨v, rfl⟩ := ofSeq_surjective p
  have h : ∀ᶠ i in U, (2:ℝ)^(v i) ≤ (x i:ℝ) :=
    (ofSeq_le_ofSeq (f := fun i => (2:ℝ)^v i)).mp hx
  change ofSeq (fun i => (2:ℝ)^(v i * (y i:ℝ))) ≤ val _
  apply ofSeq_le_ofSeq.mpr
  apply h.mono
  intro i hi
  dsimp [powN]
  rw [Real.rpow_mul_natCast (by norm_num), Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hi _

lemma val_pow2 (x : N) : val (powN (lit 2) x) = exp (val x) := by
  have v : val (lit 2) = exp 1 := by simp [val_lit, exp_one]
  simpa using le_antisymm (pow_up (lit 2) x 1 v.le) (pow_lo (lit 2) x 1 v.ge)

lemma lit_up (a n : ℕ) (h : decide (a ≤ 2^n) = true) : Up (val (lit a)) n := by
  rw [Up, ← val_lit, ← val_pow2, val_le]
  exact .of_forall (fun _ => of_decide_eq_true h)

lemma lit_lo (a n : ℕ) (h : decide (2^n ≤ a) = true) : Lo (val (lit a)) n := by
  rw [Lo, ← val_lit, ← val_pow2, val_le]
  exact .of_forall (fun _ => of_decide_eq_true h)

lemma lit_dy (a n : ℕ) (h : decide (a = 2^n) = true) : Dy (lit a) :=
  .of_forall (fun _ => ⟨n, of_decide_eq_true h⟩)

lemma mul_dy (x y : N) (hx : Dy x) (hy : Dy y) : Dy (mulN x y) := by
  apply (hx.and hy).mono
  rintro i ⟨⟨k, h⟩, l, h'⟩
  exact ⟨k+l, by simp [mulN, h, h', pow_add]⟩

lemma pow_dy (x y : N) (hx : Dy x) : Dy (powN x y) := by
  apply hx.mono
  rintro i ⟨k, h⟩
  exact ⟨k * y i, by simp [powN, h, pow_mul]⟩

lemma dy_dvd (x y : N) (hx : Dy x) (hy : Dy y) (h : val x ≤ val y) : Dvd x y := by
  apply ((hx.and hy).and (val_le.mp h)).mono
  rintro i ⟨⟨⟨k, u⟩, l, v⟩, hle⟩
  rw [u, v] at hle ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp hle)

lemma div_dy (x y : N) (hx : Dy x) (hy : Dy y) (h : val y ≤ val x) : Dy (divN x y) := by
  apply ((hx.and hy).and (val_le.mp h)).mono
  rintro i ⟨⟨⟨k, u⟩, l, v⟩, hle⟩
  rw [v, u] at hle
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le
    ((Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp hle)
  exact ⟨r, by simp [divN, u, v, pow_add]⟩

lemma div_le (x y : N) : val (divN x y) ≤ val x :=
  val_le.mpr (.of_forall (fun _ => Nat.div_le_self ..))

lemma div_up (x y : N) (p q : ℝ*) (hx : Up (val x) p) (hy : Lo (val y) q) :
    Up (val (divN x y)) (p-q) := by
  apply le_of_mul_le_mul_right _ (exp_pos q)
  rw [← exp_add, sub_add_cancel]
  apply (mul_le_mul_of_nonneg_left hy (val_nn _)).trans
  apply le_trans _ hx
  rw [← val_mul, val_le]
  exact .of_forall (fun _ => Nat.div_mul_le_self ..)

lemma div_lo_dvd (x y : N) (p q : ℝ*) (hx : Lo (val x) p) (hy : Up (val y) q)
    (h : Dvd y x) : Lo (val (divN x y)) (p-q) := by
  apply le_of_mul_le_mul_right _ (exp_pos q)
  rw [← exp_add, sub_add_cancel]
  refine le_trans hx (le_trans ?_ (mul_le_mul_of_nonneg_left hy (val_nn _)))
  rw [← val_mul, val_le]
  exact h.mono (fun _ t => (Nat.div_mul_cancel t).ge)

lemma div_lo (x y : N) (p q : ℝ*) (hx : Lo (val x) p) (hy : Up (val y) q)
    (hp : 0 < val y) (h : val y ≤ val x) : Lo (val (divN x y)) (p-q-1) := by
  apply le_of_mul_le_mul_right _ (exp_pos (q+1))
  rw [← exp_add, show p-q-1+(q+1)=p by ring, exp_add, exp_one]
  refine le_trans hx (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy (by norm_num)) (val_nn _)))
  rw [show (2:ℝ*)=val (lit 2) by simp [val_lit], ← val_mul, ← val_mul, val_le]
  rw [← val_zero, val_lt] at hp
  apply (hp.and (val_le.mp h)).mono
  rintro i ⟨h₁, h₂⟩
  dsimp [lit, mulN, divN] at *
  let d := x i / y i
  have ht : y i ≤ y i * d := Nat.le_mul_of_pos_right _ (Nat.div_pos h₂ h₁)
  calc
    _ = x i % y i + y i * d := (Nat.mod_add_div ..).symm
    _ ≤ y i * d + y i * d := Nat.add_le_add_right ((Nat.mod_lt _ h₁).le.trans ht) _
    _ = d * (y i * 2) := by ring

lemma log_upper (c : Bool) (x : N) (p : ℝ*) (hp : 0 ≤ p) (hx : Up (val x) p) :
    val (logN c x) ≤ p+1 := by
  rw [← exp_le, ← val_pow2, exp_add, exp_one]
  have hp1 : (1:ℝ*) ≤ exp p := by rwa [← exp_zero, exp_le]
  by_cases h : val x = 0
  · suffices val (powN (lit 2) (logN c x)) = 1 by linarith
    rw [← val_zero, val_eq] at h
    rw [← val_one, val_eq]
    apply h.mono
    intro i hi
    change x i = 0 at hi
    cases c <;> simp [powN, logN, logOp, lit, hi]
  apply le_trans _ (mul_le_mul_of_nonneg_right hx (by norm_num))
  rw [show (2:ℝ*)=val (lit 2) by simp [val_lit], ← val_mul, val_le]
  have h' := lt_of_le_of_ne (val_nn x) (Ne.symm h)
  rw [← val_zero, val_lt] at h'
  apply h'.mono
  intro i hi
  change 0 < x i at hi
  have hu : logOp c (x i) ≤ Nat.log 2 (x i)+1 := by
    cases c
    · exact Nat.le_succ _
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) _).le
  calc
    _ ≤ 2^(Nat.log 2 (x i)+1) := (Nat.pow_le_pow_iff_right (by decide)).mpr hu
    _ ≤ x i * 2 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hi.ne')

lemma log_lower (c : Bool) (x : N) (p : ℝ*) (hx : Lo (val x) p) :
    p-1 ≤ val (logN c x) := by
  rw [sub_le_iff_le_add, ← exp_le, exp_add, ← val_pow2, exp_one]
  refine le_trans hx ?_
  rw [show (2:ℝ*)=val (lit 2) by simp [val_lit], ← val_mul, val_le]
  apply Eventually.of_forall
  intro i
  change x i ≤ 2^(logOp c (x i))*2
  rw [← pow_succ]
  cases c
  · exact (Nat.lt_pow_succ_log_self (by decide) _).le
  · exact (Nat.clog_le_iff_le_pow (by decide)).mp (Nat.le_succ _)

lemma log_dy (c : Bool) (x : N) (h : Dy x) :
    exp (val (logN c x)) = val x := by
  rw [← val_pow2, val_eq]
  apply h.mono
  rintro i ⟨k, hk⟩
  change 2 ^ logOp c (x i) = x i
  cases c
  · simp [hk, logOp, Nat.log_pow (by decide : 1 < 2)]
  · simp [hk, logOp, Nat.clog_pow 2 _ (by decide)]

lemma log_dy_exact (c : Bool) (x : N) (p : ℝ*) (h : Dy x)
    (u : Up (val x) p) (l : Lo (val x) p) : val (logN c x) = p :=
  le_antisymm (exp_le.mp ((log_dy c x h).le.trans u))
    (exp_le.mp (le_trans l (log_dy c x h).ge))

end OAI.Tactic.Langlands.Grows

/-!
## Certificate plumbing for evaluating expressions
-/

namespace OAI.Tactic.Langlands.Grows

/- Changing exponents -/

lemma upEq (x p q : ℝ*) (e : p=q) (h : Up x p) : Up x q := e ▸ h
lemma loEq (x p q : ℝ*) (e : p=q) (h : Lo x p) : Lo x q := e ▸ h

lemma upVia (x y p : ℝ*) (e : x ≤ y) (h : Up y p) : Up x p := le_trans e h
lemma loVia (x y p : ℝ*) (e : y ≤ x) (h : Lo y p) : Lo x p := le_trans h e

/-- Up via sum. -/
lemma upAdd (x y p : ℝ*) (hx : Up x p) (hy : Up y p) : Up (x+y) (p+1) := by
  rw [Up, exp_add, exp_one, mul_two]; exact add_le_add hx hy

lemma loHalf (x y p : ℝ*) (hle : y ≤ x+x) (h : Lo y p) : Lo x (p-1) := by
  have e : exp (p-1)*2 = exp p := by rw [← exp_one, ← exp_add, sub_add_cancel]
  unfold Lo at *
  linarith

lemma expCmp (x y p q : ℝ*) (u : Up x p) (l : Lo y q) (h : p ≤ q) : x ≤ y :=
  le_trans (up_move u h) l

lemma natLoZero (x : N) (p : ℝ*) (l : Lo (val x) p) : Lo (val x) 0 := by
  have h := lo_pos l
  rw [Lo, exp_zero, ← val_one, val_le]
  rw [← val_zero, val_lt] at h
  exact h

lemma upZero : Up 0 0 := (exp_pos _).le

/- Polynomial image -/

def minus (x y : ℝ*) := x-y
def cn (n : ℕ) : ℝ* := n

lemma refl' (x : ℝ*) : x=x := rfl
lemma trans' (x y z : ℝ*) : x=y → y=z → x=z := Eq.trans
lemma eqLE (x y : ℝ*) : x=y → x ≤ y := Eq.le
lemma eqGE (x y : ℝ*) : x=y → y ≤ x := Eq.ge
lemma leMove (x y p q : ℝ*) (hx : x=p) (hy : y=q) (h : p ≤ q) : x ≤ y := hx.symm ▸ hy.symm ▸ h
lemma plusEq (x y p q r : ℝ*) (hx : x=p) (hy : y=q) (h : p+q=r) : x+y=r := by rw [hx, hy, h]
lemma minusEq (x y p q r : ℝ*) (hx : x=p) (hy : y=q) (h : p-q=r) : x-y=r := by rw [hx, hy, h]
lemma timesEq (x y p q r : ℝ*) (hx : x=p) (hy : y=q) (h : p*q=r) : x*y=r := by rw [hx, hy, h]

lemma cnRep (a : ℕ) : cn a = cons (Int.ofNat a) 1 0 := by simp [cons, cn]
lemma cnZero : cn 0 = 0 := Nat.cast_zero
lemma oneRep : 1 = cons 1 1 0 := by simp [cons]
lemma atomRep (x : ℝ*) : x = cons 1 (x*1) 0 := by simp [cons]

/-- Exact polynomial rep for low literal powers. -/
lemma powZero (x : N) : val (powN x (lit 0)) = 1 := by
  rw [← val_one, val_eq]
  exact .of_forall (fun _ => pow_zero _)

lemma powSucc (x : N) (n : ℕ) : val (powN x (lit (n+1))) = val (powN x (lit n))*val x := by
  rw [← val_mul, val_eq]
  exact .of_forall (fun _ => pow_succ _ _)

/- Lattice choices -/

lemma add_ge_l (x y : N) : val x ≤ val (addN x y) := by
  rw [val_add]; exact le_add_of_nonneg_right (val_nn _)

lemma add_ge_r (x y : N) : val y ≤ val (addN x y) := by
  rw [val_add]; exact le_add_of_nonneg_left (val_nn _)

lemma val_min (x y : N) : val (minN x y) = min (val x) (val y) := by
  rcases le_total (val x) (val y) with h|h
  · rw [min_eq_left h, val_eq]
    exact (val_le.mp h).mono (fun _ => min_eq_left)
  · rw [min_eq_right h, val_eq]
    exact (val_le.mp h).mono (fun _ => min_eq_right)

lemma val_max (x y : N) : val (maxN x y) = max (val x) (val y) := by
  rcases le_total (val x) (val y) with h|h
  · rw [max_eq_right h, val_eq]
    exact (val_le.mp h).mono (fun _ => max_eq_right)
  · rw [max_eq_left h, val_eq]
    exact (val_le.mp h).mono (fun _ => max_eq_left)

lemma min_left (x y : N) : val (minN x y) ≤ val x := by
  rw [val_min]; exact min_le_left ..

lemma min_pick_left (x y : N) (h : val x ≤ val y) :
    val (minN x y) = val x := by rw [val_min, min_eq_left h]

lemma min_right (x y : N) : val (minN x y) ≤ val y := by
  rw [val_min]; exact min_le_right ..

lemma min_pick_right (x y : N) (h : val y ≤ val x) :
    val (minN x y) = val y := by rw [val_min, min_eq_right h]

lemma minBoth (x y : N) (p : ℝ*) (hx : Lo (val x) p) (hy : Lo (val y) p) :
    Lo (val (minN x y)) p := by
  rw [val_min]; exact le_min hx hy

lemma max_left (x y : N) : val x ≤ val (maxN x y) := by
  rw [val_max]; exact le_max_left ..

lemma max_pick_left (x y : N) (h : val y ≤ val x) :
    val (maxN x y) = val x := by rw [val_max, max_eq_left h]

lemma max_right (x y : N) : val y ≤ val (maxN x y) := by
  rw [val_max]; exact le_max_right ..

lemma max_pick_right (x y : N) (h : val x ≤ val y) :
    val (maxN x y) = val y := by rw [val_max, max_eq_right h]

lemma maxBoth (x y : N) (p : ℝ*) (hx : Up (val x) p) (hy : Up (val y) p) :
    Up (val (maxN x y)) p := by
  rw [val_max]; exact max_le hx hy

lemma dy_via (x y : N) (e : val x = val y) (h : Dy y) : Dy x :=
  ((val_eq.mp e).and h).mono (fun _ t => t.1.symm ▸ t.2)

lemma posTerm (a : ℕ) (x p : ℝ*) :
    cons (Int.ofNat a) x p = val (lit a)*x+p := by simp [cons, val_lit]
lemma posLast (a : ℕ) (x : ℝ*) :
    cons (Int.ofNat a) x 0 = val (lit a)*x := by rw [posTerm, add_zero]
lemma dropTerm (a : ℕ) (x p : ℝ*) (h : 0 ≤ x) : cons (-(posInt a)) x p ≤ p := by
  rw [cons, Int.cast_neg, add_le_iff_nonpos_left]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (posInt_nn _)) h

lemma bitTrue : true = true := rfl

/- Initial scale -/
lemma high_up (x : ℝ*) (h : High x) : Up x (log x) := (exp_log h.pos).ge
lemma high_lo (x : ℝ*) (h : High x) : Lo x (log x) := (exp_log h.pos).le
lemma high_nn (x : ℝ*) (h : High x) : 0 ≤ x := h.pos.le

lemma add_zero_l (x y : N) (h : val x = 0) : val (addN x y) = val y := by rw [val_add, h, zero_add]
lemma add_zero_r (x y : N) (h : val y = 0) : val (addN x y) = val x := by rw [val_add, h, add_zero]

lemma mul_zero_l (x y : N) (h : val x = 0) : val (mulN x y) = val (lit 0) := by
  rw [val_mul, h, zero_mul, val_zero]
lemma mul_zero_r (x y : N) (h : val y = 0) : val (mulN x y) = val (lit 0) := by
  rw [val_mul, h, mul_zero, val_zero]

lemma pow_zero_eq (x y : N) (h : val y = 0) : val (powN x y) = val (lit 1) := by
  rw [← val_zero, val_eq] at h
  rw [val_eq]
  exact h.mono (fun _ hi => by simp [powN, hi, lit])

end OAI.Tactic.Langlands.Grows

/-!
## Eventual estimates by taking a hypothetical bad sequence
-/

namespace OAI.Tactic.Langlands.Grows

open Filter Hyperreal

def Index (n : N) := Tendsto n U atTop

def Holds (p : ℕ → Prop) := ∀ᶠ i in U, p i

def NoBad (p : ℕ → Prop) := ¬ (∀ i, ¬ p i)

lemma start (p : ℕ → Prop) (h : ∀ n : N, Index n → NoBad (fun i => p (n i))) :
    ∀ᶠ n in atTop, p n := by
  by_contra hb
  choose n hn using frequently_atTop.mp (not_eventually.mp hb)
  apply h n _ (fun i => (hn i).2)
  have hU : U ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  exact tendsto_atTop_mono (fun i => (hn i).1) (tendsto_id.mono_left hU)

lemma high_index (n : N) (h : Index n) : High (val n) := by
  intro a
  change ofSeq (fun _ => a) ≤ val n
  obtain ⟨k, hk⟩ := exists_nat_ge a
  exact ofSeq_le_ofSeq.mpr ((h.eventually (eventually_ge_atTop k)).mono
    (fun _ e => hk.trans (Nat.cast_le.mpr e)))

universe u

lemma noBad_forall (α : ℕ → Sort u) (p : ∀ i, α i → Prop)
    (h : ∀ x : ∀ i, α i, NoBad (fun i => p i (x i))) :
    NoBad (fun i => ∀ x : α i, p i x) := by
  intro hb
  choose x hx using fun i => not_forall.mp (hb i)
  exact h x hx

lemma finishBad (p : ℕ → Prop) (h : Holds p) : NoBad p := by
  obtain ⟨i, hi⟩ := Eventually.exists (f := (hyperfilter ℕ : Filter ℕ)) h
  exact fun h => h i hi

lemma hintAll (p : ℕ → Prop) (h : ∀ i, p i) : Holds p := .of_forall h

lemma hintConst (p : Prop) (h : p) : Holds (fun _ => p) := hintAll _ (fun _ => h)

lemma hintEvent (n : N) (h : Index n) (p : ℕ → Prop) (hp : ∀ᶠ i in atTop, p i) :
    Holds (fun i => p (n i)) := h.eventually hp

lemma hintLeft (p q : ℕ → Prop) (h : Holds (fun i => p i ∧ q i)) : Holds p :=
  h.mono (fun _ => And.left)

lemma hintRight (p q : ℕ → Prop) (h : Holds (fun i => p i ∧ q i)) : Holds q :=
  h.mono (fun _ => And.right)

lemma hintLE (x y : N) : Holds (fun i => x i ≤ y i) → val x ≤ val y := val_le.mpr
lemma hintLT (x y : N) : Holds (fun i => x i < y i) → val x ≤ val y :=
  fun h => (val_lt.mpr h).le
lemma hintSucc (x y : N) : Holds (fun i => x i < y i) → val (addN x (lit 1)) ≤ val y :=
  val_le.mpr
lemma hintPred (x y : N) (h : Holds (fun i => x i < y i)) : val x ≤ val y-1 := by
  rw [le_sub_iff_add_le, ← val_one, ← val_add]
  exact hintSucc x y h
lemma hintEq (x y : N) : Holds (fun i => x i = y i) → val x = val y := val_eq.mpr
lemma hintEqR (x y : N) : Holds (fun i => y i = x i) → val x = val y :=
  fun h => (val_eq.mpr h).symm

lemma doneLE (x y : N) : val x ≤ val y → Holds (fun i => x i ≤ y i) := val_le.mp

lemma doneLT (x y : N) :
    val (addN x (lit 1)) ≤ val y → Holds (fun i => x i < y i) :=
  doneLE (addN x (lit 1)) y

lemma doneEq (x y : N) (h : val x ≤ val y) (k : val y ≤ val x) :
    Holds (fun i => x i = y i) := val_eq.mp (le_antisymm h k)

lemma doneNe (x y : N) (h : Holds (fun i => x i < y i)) :
    Holds (fun i => x i ≠ y i) := h.mono (fun _ => ne_of_lt)

lemma doneNe' (x y : N) (h : Holds (fun i => y i < x i)) :
    Holds (fun i => x i ≠ y i) := h.mono (fun _ => ne_of_gt)

-- Parser checks
def topNat : Filter ℕ := atTop
def natGE (x y : ℕ) := y ≤ x
def natGT (x y : ℕ) := y < x
def natDvd (x y : ℕ) := x ∣ y

end OAI.Tactic.Langlands.Grows

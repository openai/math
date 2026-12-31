module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fabric

/-!
# Gaining contact depth from extra letters

A profile with more occupation on each active row of a folding dominates
a smaller one, through depth given by cross-contact times the surplus.
The vertical prime counts just as another atom.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open _root_.NumberField Mesh Thick Filter Topology

namespace Jets

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField}

namespace Site

variable (w : Site K q)

section
variable (x : StepProfile K.G) (d : ℝ)

/-- Total row mass: unfolded sum plus vertical. Used with d nonnegative. -/
def load (s) (r : w.Row) := w.P.fold x s r + d / w.fee

/-- Active sticks on that row. -/
def Uses (s : ℝ) (r : w.Row) : Stick K.G → Prop
  | none => 0 < d
  | some a => w.seat a = r ∧ weight q x s a ≠ 0

/-- Coefficient for a shape. -/
def coeff (j : ℕ) (s : ℝ) :=
  word w.emb (sketch q x (N j) s) (tileDepth q d j)

/-- Bundle actually used in finite shapes. -/
abbrev actual (j : ℕ) (s : ℝ) :=
  w.bundle (sketch q x (N j) s) (tileDepth q d j)

/-- Row mass upper bound. -/
def loadBound (r : w.Row) := w.P.peak x r + d / w.fee

lemma le_loadBound (s r) : w.load x d s r ≤ w.loadBound x d r :=
  add_le_add (w.P.le_peak w.valid.L_pos x s r) le_rfl

lemma load_nonneg (hd : 0 ≤ d) (s r) : 0 ≤ w.load x d s r :=
  add_nonneg (w.P.fold_nonneg ..) (div_nonneg hd w.fee_pos.le)

lemma actual_upper (hd : 0 ≤ d) (j) {s} (hs : s ∈ shell q) (r) :
    ((w.actual x d j s r).card:ℝ) ≤ w.load x d s r * N j := by
  rw [actual, bundle_card, Nat.cast_add, Nat.cast_mul, load, add_mul]
  apply add_le_add
  · rw [mul_comm]
    exact lane_sketch_le _ w.log x (N_pos j).le hs r
  refine (mul_le_mul_of_nonneg_left (steps_le (div_nonneg hd (pos_log_prime q).le) j)
    w.e_pos.le).trans ?_
  rw [fee, div_div_eq_mul_div]
  unfold L
  exact le_of_eq (by ring)

lemma load_pos (hd : 0 ≤ d) {j s r} (hs : s ∈ shell q) (h : w.actual x d j s r ≠ 0) :
    0 < w.load x d s r := by
  apply pos_of_mul_pos_left _ (N_pos j).le
  exact (w.actual_upper x d hd j hs r).trans_lt' (by exact_mod_cast Multiset.card_pos.mpr h)

lemma actual_lower :
    ∃ C : ℝ, ∀ j s, s ∈ shell q → ∀ r,
      w.load x d s r * N j ≤ ((w.actual x d j s r).card:ℝ) + C := by
  obtain ⟨C,hC,g⟩ := le_lane_sketch _ w.log x
  obtain ⟨b,hb⟩ := (Set.finite_range (w.P.peak x)).bddAbove
  refine ⟨C*b + w.P.e,?_⟩
  intro j s hs r
  have le := mul_le_mul_of_nonneg_left ((w.P.le_peak w.valid.L_pos x s r).trans
    (hb ⟨r,rfl⟩)) hC
  rw [actual, bundle_card,Nat.cast_add,Nat.cast_mul,load,fee,div_div_eq_mul_div,tileDepth]
  unfold L
  rw [← div_mul_eq_mul_div]
  linarith [g (N j) s hs r, mul_le_mul_of_nonneg_left
    (lt_steps_add_one (d / Real.log q.val) j).le w.e_pos.le]

lemma use_actual (j) {s} (hs : s ∈ shell q) (r a) (ha : a ∈ w.actual x d j s r) :
    w.Uses x d s r a := by
  cases a
  · change 0 < d
    exact lt_of_not_ge fun h => ((w.bundle_none ..).mp ha)
      (steps_eq_zero (div_nonpos_of_nonpos_of_nonneg h (pos_log_prime q).le) j)
  · obtain ⟨m,e⟩ := (w.bundle_some ..).mp ha
    exact ⟨e,weight_ne x hs m⟩

lemma uses_on (s r a) (ha : w.Uses x d s r a) : w.On r a := by
  cases a
  · trivial
  · exact ha.1

end

/-- Racing ahead on each active row. -/
structure Outrun (x : StepProfile K.G) (d : ℝ) (y : StepProfile K.G) (e δ c : ℝ) :
    Prop where
  touch : ∀ s ∈ shell q, ∀ r a b, w.Uses x d s r a → w.Uses y e s r b → a ≠ b →
    c ≤ w.touch a b * Real.exp s
  surplus : ∀ s ∈ shell q, ∀ r, 0 < w.load x d s r →
    w.load x d s r + δ ≤ w.load y e s r
  nonneg : 0 ≤ c

lemma outrun_divides [BoxBranchAPI] {x d y e δ c} (hd : 0 ≤ d)
    (h : w.Outrun x d y e δ c) {t} (ht : t < δ*c) :
    ∀ᶠ j in U.f, ∀ s ∈ shell q,
      Divides s (w.coeff x d j s) (w.coeff y e j s) (t * N j) := by
  obtain ⟨C,g⟩ := w.actual_lower y e
  filter_upwards [tendsto_N.eventually (eventually_ge_atTop (C*c / (δ*c-t)))] with j hj
  intro s hs
  apply w.divides_word
  intro r
  refine (w.divides_trunk r (w.actual x d j s r) (w.actual y e j s r)
    h.nonneg (w.bundle_on _ _ r) (w.bundle_on _ _ r) ?_ ?_).dvd_right (w.tail ..).dvd
  · intro a ha b hb
    exact h.touch s hs r a b (w.use_actual x d j hs r a ha) (w.use_actual y e j hs r b hb)
  · intro ne
    have g₁ := mul_le_mul_of_nonneg_right
      (h.surplus s hs r (w.load_pos x d hd hs ne)) (N_pos j).le
    have g₂ : δ * N j - C ≤
        ((w.actual y e j s r).card:ℝ) + 1 - (w.actual x d j s r).card := by
      linarith [g j s hs r, w.actual_upper x d hd j hs r]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right g₂ h.nonneg)
    linarith [(div_le_iff₀ (sub_pos.mpr ht)).mp hj]

/-- Vertical contact lower bound, depending only on static support. -/
def basePay (x : StepProfile K.G) := w.fee * Real.exp x.support.left

lemma pay_pos (x) : 0 < w.basePay x := mul_pos w.fee_pos (Real.exp_pos _)

lemma pay_le {x d s r a} (ha : w.Uses x d s r (some a)) :
    w.basePay x ≤ w.touch (some a) none * Real.exp s := by
  have hr : (rise q s a.1,a.2) ∈ x.support := ha.2
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (x.support.le_hull hr).1)
    w.fee_pos.le).trans ?_
  rw [exp_rise,touch]
  exact le_of_eq (by ring)

def margin (x : StepProfile K.G) (d t : ℝ) (r) :=
  w.loadBound x d r + 2*t / w.basePay x

def chunks (x : StepProfile K.G) (d t : ℝ) (j : ℕ) (r) :=
  steps (w.margin x d t r) j

/-- Division of an integer following from digit precision. -/
lemma divides_integer [BoxBranchAPI] (x : StepProfile K.G) {d} (hd : 0 ≤ d) (t : ℝ)
    (j : ℕ) (a : 𝓞 K)
    (h : ∀ r, ‖w.bend r a‖ ≤ pRad q (w.chunks x d t j r / (w.P.e:ℝ))) :
    ∀ s ∈ shell q, Divides s (w.coeff x d j s) (algebraMap _ _ a) (2*t * N j) := by
  intro s hs
  apply w.divides_word
  intro r
  let ys := Multiset.replicate (w.chunks x d t j r) (none : Stick K.G)
  have dvd : w.trunk r ys ∣ algebraMap _ _ a := by
    rw [trunk,Multiset.map_replicate,Multiset.prod_replicate]
    exact ((w.digitAt r).dvd ..).mpr (h r)
  refine (w.divides_trunk r (w.actual x d j s r) ys (w.pay_pos x).le
    (w.bundle_on _ _ r) ?_ ?_ ?_).dvd_right dvd
  · intro _ hb
    rcases Multiset.mem_replicate.mp hb with ⟨_,rfl⟩
    trivial
  · intro b hb c hc
    rcases Multiset.mem_replicate.mp hc with ⟨_,rfl⟩
    intro ne
    cases b
    · contradiction
    · exact w.pay_le (w.use_actual x d j hs r _ hb)
  · intro _
    rw [← div_le_iff₀ (w.pay_pos x),← div_mul_eq_mul_div]
    have f : w.margin x d t r * N j ≤ (ys.card:ℝ) + 1 := by
      rw [Multiset.card_replicate]
      exact (lt_steps_add_one ..).le
    rw [margin] at f
    linarith [w.actual_upper x d hd j hs r,
      mul_le_mul_of_nonneg_right (w.le_loadBound x d s r) (N_pos j).le]

end Site
end Jets

namespace Reed

open Jets Analysis.Langlands.Square MT

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField}

/-- A cube where division works pointwise admits a common scale for any lower temperature. -/
lemma common_scale {I : Set ℝ} (i : Piece (q:ℕ) I) (hne : I.Nonempty)
    {x y : AinfOrder q K} {t} (h : ∀ s ∈ I, Site.Divides s x y t)
    {u} (hu : 0 ≤ u) (le : u < t) (A : Cut) :
    ∃ r, Shade .base q (Slots.plate I A u) r ∧ y ∈ boxSlice q x r := by
  let a := sInf I
  have lo : BddBelow I := ⟨0,fun _ hs => (i.sub hs).1⟩
  have p := L_pos q
  have hp := mul_pos p (Real.exp_pos a)
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (div_lt_div_of_pos_right le hp)
  have pr : 0 < (r:ℝ) := (div_nonneg hu hp.le).trans_lt h₁
  have hr : 0 < r := by exact_mod_cast pr
  have hz : a ∈ closure I := csInf_mem_closure hne lo
  refine ⟨r, ⟨hr,fun _ => Slots.energyLE_plate (mul_nonneg pr.le p.le)
    (fun _ hs => csInf_le lo hs) ?_⟩,?_⟩
  · rw [mul_assoc]
    exact ((div_lt_iff₀ hp).mp h₁).le
  · by_contra n
    have l : t ≤ r*L q*Real.exp a := by
      have sub : closure I ⊆ {s | t ≤ (r*L q)*Real.exp s} := closure_minimal
        (fun _ hs => le_of_not_ge fun l => n (h _ hs r hr.le l))
        (isClosed_le continuous_const (continuous_const.mul Real.continuous_exp))
      exact sub hz
    rw [mul_assoc] at l
    exact ((lt_div_iff₀ hp).mp h₂).not_ge l

variable {B : Bank} {O : Optic B q .base} (R : Reed O)

/-- Finite local master for a static profile and a digit amount. -/
def sheet (w : Site K q) (j : ℕ) (x : StepProfile K.G) (d t : ℝ) :=
  R.mosaic w.emb (sketch q x (N j)) (tileDepth q d j) Set.univ (t * N j) (shell q)

variable [BoxBranchAPI] [Echo.Console B]

lemma sheet_divides (w : Site K q) (j : ℕ) {x d y e t}
    (h : ∀ s ∈ shell q, Site.Divides s (w.coeff x d j s) (w.coeff y e j s) (t * N j))
    {u} (hu : 0 ≤ u) (le : u < t) :
    R.sheet w j x d u ≤ R.sheet w j y e u := by
  apply R.mosaic_le_local _ _ _ (all _) .univ .univ
  intro I i sub a ha flat flat'
  have g : ∀ s ∈ I, Site.Divides s (w.coeff x d j a) (w.coeff y e j a) (t * N j) := by
    intro s hs
    rw [Site.coeff,Site.coeff,flat ha hs,flat' ha hs]
    exact h s (sub hs)
  obtain ⟨r,S,m⟩ := common_scale i ⟨a,ha⟩ g (mul_nonneg hu (N_pos j).le)
    (mul_lt_mul_of_pos_right le (N_pos j)) Set.univ
  exact R.slot_slice (i.strip .univ _) (play_word _ _ _) (play_word _ _ _) S m _

lemma sheet_fits (w : Site K q) (j : ℕ) (x) {d} (hd : 0 ≤ d) {t} (ht : 0 < t)
    (b : Port K)
    (h : ∀ a ∈ b.ideal j, ∀ r, ‖w.bend r a‖ ≤ pRad q (w.chunks x d t j r / (w.P.e:ℝ))) :
    (R.sheet w j x d t).Fits (b.red j).toAddMonoidHom := by
  apply R.mosaic_fits _ _ _ (all _) .univ (b.surjective_red j)
  intro I i sub a ha flat
  apply R.listen_fits (b.surjective_red j)
  intro z hz
  have g : ∀ s ∈ I, Site.Divides s (w.coeff x d j a) (mic q K z) (2*t * N j) := by
    intro s hs
    rw [Site.coeff,flat ha hs]
    exact w.divides_integer x hd t j z (h z (Ideal.Quotient.eq_zero_iff_mem.mp hz)) s (sub hs)
  obtain ⟨r,S,m⟩ := common_scale i ⟨a,ha⟩ g (mul_nonneg ht.le (N_pos j).le)
    (mul_lt_mul_of_pos_right (by linarith) (N_pos j)) Set.univ
  exact R.slice_ann (i.strip .univ _) (play_word _ _ _) S m

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy

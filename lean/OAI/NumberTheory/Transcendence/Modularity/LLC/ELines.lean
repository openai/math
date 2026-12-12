module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgKsup
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GUnits
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BAPI
public import Mathlib.Topology.LocallyConstant.Algebra


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open GLq
variable (q : Nat.Primes)

/-! ## One element generating Iwahori modulo Γ₁ -/

def wK : GLq.K q := ⟨_, w_mem_K _⟩

abbrev IW := (I q).subgroupOf (GLq.K q)

/-- Bottom-right character (cf GLAd.br). -/
def χiw : IW q →* (ZMod (q.val ^ 1))ˣ :=
  (G2.br _).comp (((red q 1).comp (IW q).subtype).codRestrict _
    (fun x => (G2.mem_B ..).mpr ((mem_K0_red ..).mp x.property)))

lemma χiw_val (x : IW q) :
    ↑(χiw q x) = red q 1 x.val 1 1 :=
  G2.val_br _ _

lemma χiw_ker (x : IW q) :
    χiw q x = 1 ↔ x.val.val ∈ K1 q 1 := by
  rw [mem_K1_red, and_iff_right ((mem_K0_red ..).mp x.property)]
  rw [Units.ext_iff, χiw_val, Units.val_one]

def GoodGenerator (g : IW q) : Prop :=
  (wK q * g.val * (wK q)⁻¹).val ∈ K1 q 1 ∧
  ((wK q)⁻¹ * g.val * wK q).val ∈ K1 q 1 ∧
  ∀ x, ∃ r : ℕ, (χiw q g) ^ r = χiw q x

lemma good_exists : ∃ g, GoodGenerator q g := by
  have : IsCyclic (ZMod (q.val ^ 1))ˣ := by rw [pow_one]; infer_instance
  obtain ⟨⟨_,g,rfl⟩,hg⟩ := IsCyclic.exists_monoid_generator (α := (χiw q).range)
  have hu := norm_I_11 q _ g.property
  let u := Units.mk0 _ (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero))
  have hd : d q u ∈ I q := (d_mem_K0 ..).mpr hu
  let t : IW q := ⟨⟨_,K0_le _ _ hd⟩,hd⟩
  have he : t.val.val 1 1 = g.val.val 1 1 := by simp [t,u]
  have ha : a q u ∈ K1 q 1 := (a_mem_K1 ..).mpr hu
  refine ⟨t, ?_, ?_, fun x => ?_⟩
  · change w q * d q u * (w q)⁻¹ ∈ _
    rw [G2.w_d, mul_inv_cancel_right]
    exact ha
  · change (w q)⁻¹ * d q u * w q ∈ _
    rw [mul_assoc, ← G2.w_a, inv_mul_cancel_left]
    exact ha
  have : χiw q t = χiw q g := by
    rw [Units.ext_iff, χiw_val, χiw_val, red_entry_eq, he, sub_self, norm_zero, pow_one]
    exact (r_pos q).le
  rw [this]
  obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff ..).mp (hg ⟨_,x,rfl⟩)
  exact ⟨i, congrArg Subtype.val hi⟩

def spinner : GLq.K q := (good_exists q).choose.val
lemma spinner_mem : spinner q ∈ IW q := (good_exists q).choose.property

variable {q}

lemma exists_power_spinner {g : GLq.K q} (hg : g ∈ IW q) :
    ∃ r : ℕ, (g * (spinner q ^ r)⁻¹).val ∈ K1 q 1 := by
  let t : IW q := ⟨g,hg⟩
  obtain ⟨r,hr⟩ := (good_exists q).choose_spec.2.2 t
  exact ⟨r, (χiw_ker q (t * ((good_exists q).choose ^ r)⁻¹)).mp
    (by rw [map_mul, map_inv, map_pow, hr, mul_inv_cancel])⟩

lemma wK_not_mem : wK q ∉ IW q := by
  change w q ∉ I q
  simpa using (nw_not_I q 0)

lemma iw_w_iw {g : GLq.K q} (hg : g ∉ IW q) :
    ∃ i ∈ IW q, ∃ j ∈ IW q, g = i * wK q * j := by
  obtain ⟨m,hm,-⟩ := nw_reps q g.val g.property hg
  have hn : n q m.val ∈ I q := (n_mem_K0 ..).mpr (norm_nat ..)
  let i : GLq.K q := ⟨_,K0_le _ _ hn⟩
  exact ⟨i,hn,(i * wK q)⁻¹ * g,hm,(mul_inv_cancel_left ..).symm⟩

/-- The basic detection property. -/
structure Lines (q : Nat.Primes) (d : ℕ) (V : Type*) [AddCommGroup V] where
  act (g : GLq.K q) : V →+ V
  one (x) : act 1 x = x
  mul (g h) (x) : act (g*h) x = act g (act h x)
  first : V →+ V
  k1 {g : GLq.K q} (hg : g.val ∈ K1 q d) (x) : first (act g x) = first x
  detect {x} : (∀ g, first (act g x) = 0) → x = 0

namespace Lines

variable {V : Type*} [AddCommGroup V] {d : ℕ} (L : Lines q d V)

lemma detect_eq {x y} (h : ∀ g, L.first (L.act g x) = L.first (L.act g y)) : x = y :=
  sub_eq_zero.mp (L.detect (fun g => by rw [map_sub, map_sub, h, sub_self]))

abbrev Gk (q : Nat.Primes) (d : ℕ) := GLq.K q ⧸ (Kp q d).subgroupOf (GLq.K q)

instance : Finite (Gk q d) :=
  Subgroup.quotient_finite_of_isOpen _ ((isOpen_Kp ..).preimage continuous_subtype_val)

lemma kp {g : GLq.K q} (hg : g.val ∈ Kp q d) (x) : L.act g x = x := by
  refine L.detect_eq fun h => ?_
  have e : (h * g * h⁻¹).val ∈ Kp q d := (Kp_normal _ _ h.property _).mp hg
  rw [← L.k1 (Kp_le_K1 _ _ e) (L.act h x), ← L.mul, ← L.mul, inv_mul_cancel_right]

lemma congr_q {g h : GLq.K q} (e : (g : Gk q d) = h) : L.act g = L.act h := by
  ext x
  have hk := QuotientGroup.eq.mp e
  calc
    _ = L.act g (L.act (g⁻¹ * h) x) := by rw [L.kp (g := g⁻¹ * h) hk]
    _ = _ := by rw [← L.mul, mul_inv_cancel_left]

def trial (m : ℕ) (x : V) (g : GLq.K q) : V :=
  ∑ i ∈ Finset.range m, L.act (up q ^ i * g) x

lemma first_trial (m : ℕ) (x : V) (g : GLq.K q) :
    L.first (L.trial m x g) = m • L.first (L.act g x) := by
  have hu : (up q).val ∈ K1 q d := by simp [up_val]
  have hu' (i : ℕ) : (up q ^ i).val ∈ K1 q d := pow_mem hu i
  simp only [trial, map_sum, L.mul, fun i => L.k1 (hu' i),
    Finset.sum_const, Finset.card_range]

/-- Customary denominator: size of the finite quotient. -/
def mass (q : Nat.Primes) (d : ℕ) := Nat.card (Gk q d)
lemma mass_pos : 0 < mass q d := Nat.card_pos

theorem trial_fixed (m : ℕ) (x : V) (hfix : ∀ g k, L.act k (L.trial m x g) = L.trial m x g) :
    (mass q d * m) • x = mass q d • L.trial m x 1 := by
  let := Fintype.ofFinite (Gk q d)
  have hsum (g : GLq.K q) : (∑ u : Gk q d, L.act u.out (L.act g x)) =
      ∑ u : Gk q d, L.act u.out x := by
    refine (Finset.sum_congr rfl fun u _ => ?_).trans (Equiv.sum_comp
      (Equiv.mulRight (g : Gk q d)) (fun v => L.act v.out x))
    rw [← L.mul, L.congr_q (g := u.out * g) (h := ((Equiv.mulRight (g : Gk q d)) u).out)
      (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']; rfl)]
  have e (g) : mass q d • L.trial m x g = m • ∑ u : Gk q d, L.act u.out x := by
    calc
      _ = ∑ u : Gk q d, L.act u.out (L.trial m x g) := by
        simp only [hfix, Finset.sum_const, Finset.card_univ, mass, Nat.card_eq_fintype_card]
      _ = _ := by
        simp only [trial, map_sum]
        rw [Finset.sum_comm]
        simp only [hsum, Finset.sum_const, Finset.card_range]
  refine L.detect_eq fun g => ?_
  rw [e 1, ← e g, map_nsmul, map_nsmul, map_nsmul, hfix, map_nsmul, first_trial, mul_smul]

end Lines

namespace Lines

variable {d : ℕ}
variable {V U : Type*} [AddCommGroup V] [AddCommGroup U]
variable (L : Lines q d V)

/-- Additional axioms for the depth-one case. -/
structure Double (low : U →+ V) : Prop where
  depth : d = 1
  invariant (g) (y) : L.act g (low y) = low y
  mono : Function.Injective (L.first ∘ low)
  commute (g) : g ∈ IW q → ∀ x, L.first (L.act g x) = L.act g (L.first x)
  idemp (x) : L.first (L.first x) = L.first x
  cross (x) : L.first (L.act (wK q) (L.first x)) = 0
  descend (x) : L.first (L.act (spinner q) x) = L.first x →
    ∃ y, L.first (low y) = L.first x

def IsIW (x : V) : Prop := ∀ g ∈ IW q, L.act g x = x

lemma of_spinner_k1 (hd : d = 1) (x : V) (hs : L.act (spinner q) x = x)
    (hk : ∀ g : GLq.K q, g.val ∈ K1 q d → L.act g x = x) : L.IsIW x := by
  subst d
  intro g hg
  obtain ⟨r, hr⟩ := exists_power_spinner hg
  have e : L.act (spinner q ^ r) x = x := by
    clear hr
    induction r with
    | zero => rw [pow_zero, one]
    | succ r ih => rw [pow_succ, mul, hs, ih]
  have hw : g = g * (spinner q ^ r)⁻¹ * spinner q ^ r := (inv_mul_cancel_right ..).symm
  rw [hw, mul, e]
  exact hk _ hr

def paste (low : U →+ V) (u : Fin 2 → U) : V :=
  low (u 1) + L.first (low (u 0) - low (u 1))

lemma paste_const (low : U →+ V) (y) : L.paste low (fun _ => y) = low y := by
  rw [paste, sub_self, map_zero, add_zero]

namespace Double

variable {L} {low : U →+ V} (h : L.Double low)
include h

lemma fixed (x) (hx : ∀ g ∈ IW q, L.act g x - x ∈ Set.range low) :
    L.IsIW x := by
  have step (g) (hg : g ∈ IW q) (a : GLq.K q) (ha : (a * g * a⁻¹).val ∈ K1 q d) :
      L.act g x = x := by
    obtain ⟨y,e⟩ := hx g hg
    have w : y = 0 := by
      refine h.mono ?_
      simp only [Function.comp_apply, map_zero]
      rw [← h.invariant a, e, map_sub, map_sub]
      rw [← L.mul, ← inv_mul_cancel_right (a * g) a, L.mul, L.k1 ha, sub_self]
    exact sub_eq_zero.mp (e.symm.trans (by rw [w, map_zero]))
  refine L.of_spinner_k1 h.depth x (step _ (spinner_mem q) (wK q) ?_) ?_
  · rw [h.depth]
    exact (good_exists q).choose_spec.1
  · intro g hg
    exact step g ((h.depth ▸ K1_le_K0 _ _ hg :
      g.val ∈ K0 q 1)) 1 (by simpa using hg)

lemma paste_fixed (u : Fin 2 → U) : L.IsIW (L.paste low u) := by
  intro g hg
  rw [paste, map_add, h.invariant, ← h.commute g hg, map_sub (L.act g),
    h.invariant, h.invariant]

lemma detect_iw {x y} (hx : L.IsIW x) (hy : L.IsIW y)
    (a : L.first x = L.first y)
    (b : L.first (L.act (wK q) x) = L.first (L.act (wK q) y)) :
    x = y := by
  refine L.detect_eq fun g => ?_
  by_cases hg : g ∈ IW q
  · rw [hx _ hg, hy _ hg, a]
  obtain ⟨i,hi,j,hj,rfl⟩ := iw_w_iw hg
  simp only [mul, hx _ hj, hy _ hj, h.commute i hi, b]

lemma first_paste (u) :
    L.first (L.paste low u) = L.first (low (u 0)) := by
  rw [paste, map_add, h.idemp, map_sub, add_sub_cancel]

lemma second_paste (u) :
    L.first (L.act (wK q) (L.paste low u)) = L.first (low (u 1)) := by
  rw [paste, map_add, map_add, h.cross, h.invariant, add_zero]

lemma paste_injective : Function.Injective (L.paste low) := by
  intro u v e
  funext i
  refine h.mono ?_
  simp only [Function.comp_apply]
  obtain (rfl | rfl) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simpa only [h.first_paste] using congrArg L.first e
  · simpa only [h.second_paste] using congrArg (fun x => L.first (L.act (wK q) x)) e

theorem exists_paste (x) (hx : L.IsIW x) :
    ∃ u, L.paste low u = x := by
  obtain ⟨a,ha⟩ := h.descend x (by rw [hx _ (spinner_mem q)])
  have hg : (wK q)⁻¹ * spinner q * wK q ∈ IW q :=
    K1_le_K0 _ _ (good_exists q).choose_spec.2.1
  obtain ⟨b,hb⟩ := h.descend (L.act (wK q) x) (by
    rw [← L.mul, ← mul_inv_cancel_left (wK q) (spinner q * wK q), L.mul, ← mul_assoc, hx _ hg])
  refine ⟨![a,b], h.detect_iw (h.paste_fixed _) hx ?_ ?_⟩
  · rw [h.first_paste]
    exact ha
  · rw [h.second_paste]
    exact hb

theorem decompose (x) (hx : ∀ g ∈ IW q, L.act g x - x ∈ Set.range low) :
    ∃ u, L.paste low u = x :=
  h.exists_paste x (h.fixed x hx)

end Double

end Lines

def spinPeriod (q : Nat.Primes) := orderOf (χiw q (good_exists q).choose)
lemma spinPeriod_pos : 0 < spinPeriod q := orderOf_pos _

lemma spinner_pow (r : ℕ) :
    (spinner q ^ r).val ∈ K1 q 1 ↔ spinPeriod q ∣ r :=
  (χiw_ker q ((good_exists q).choose ^ r)).symm.trans
    (by rw [map_pow, spinPeriod, orderOf_dvd_iff_pow_eq_one])

/-! ## Ordinary loci -/

namespace OLGeo

open AlgebraicGeometry CategoryTheory Arith.Local _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

variable (q) (m : Lvl)

abbrev O := ordinary q m

def T := {x | x ∈ O q m ∧ label x = 1}

abbrev rot (g : GLq.K q) :=
  specialMove q (Dom.single_K m g.property)

lemma clopen_T : IsClopen ((Subtype.val : O q m → _) ⁻¹' T q m) := by
  have e : (Subtype.val : O q m → _) ⁻¹' T q m = {x | label x.val = 1} :=
    Set.ext fun x => and_iff_right x.property
  rw [e]
  exact ⟨isOpen_compl_iff.mp (label_locallyConstant q m {1}ᶜ), label_locallyConstant q m {1}⟩

lemma open_T : IsOpen (T q m) :=
  (Set.image_preimage_eq_of_subset
    (show T q m ⊆ Set.range (Subtype.val : O q m → _) from
      fun x hx => ⟨⟨x,hx.1⟩,rfl⟩)) ▸
    (isOpen_ordinary ..).isOpenMap_subtype_val _ (clopen_T q m).isOpen

lemma rot_mul (g h : GLq.K q) :
    rot q m (g*h) = rot q m g ≫ rot q m h := by
  symm
  unfold rot specialMove
  rw [← xmap_comp]
  exact congrArg _ (move_comp_eq _ _ _ (map_mul (GLAd.single q) g.val h.val).symm)

lemma rot_one : rot q m 1 = 𝟙 _ := by
  unfold rot specialMove
  rw [move_congr (hh := Dom.one (le_refl m)) (map_one (GLAd.single q)), move_id]
  exact map_id

lemma rot_pow (g : GLq.K q) (n : ℕ) :
    ⇑(rot q m (g^n)) = (⇑(rot q m g))^[n] := by
  induction n with
  | zero => rw [pow_zero, rot_one]; rfl
  | succ n ih =>
    rw [pow_succ', rot_mul, Function.iterate_succ, ← ih]
    rfl

variable {q m}
variable {x y : special q m}

lemma jac_eq {X : Type*} [TopologicalSpace X] [T0Space X] [JacobsonSpace X]
    (f : X → X) (hf : Continuous f) {s : Set X} (hs : IsOpen s)
    (h : ∀ x ∈ s, IsClosed {x} → f x = x) (x) (hx : x ∈ s) :
    f x = x := by
  refine (Specializes.antisymm (specializes_iff_forall_open.mpr ?_)
    (specializes_iff_forall_open.mpr ?_)).eq
  · intro u hu hxu
    by_contra hx'
    obtain ⟨y,⟨⟨hy,hyu⟩,hn⟩,hc⟩ := nonempty_inter_closedPoints
      (Z := s ∩ u ∩ (f ⁻¹' u)ᶜ)
      ⟨x,⟨hx,hxu⟩,hx'⟩ ((hs.inter hu).isLocallyClosed.inter
        (hu.preimage hf).isClosed_compl.isLocallyClosed)
    exact hn (show f y ∈ u from (h y hy hc).symm ▸ hyu)
  · intro u hu hxu
    by_contra hx'
    obtain ⟨y,⟨⟨hy,hyu⟩,hn⟩,hc⟩ := nonempty_inter_closedPoints
      (Z := s ∩ (f ⁻¹' u) ∩ uᶜ)
      ⟨x,⟨hx,hxu⟩,hx'⟩ ((hs.inter (hu.preimage hf)).isLocallyClosed.inter
        hu.isClosed_compl.isLocallyClosed)
    exact hn ((h y hy hc) ▸ (show f y ∈ u from hyu))

variable (hm : Safe q m)

abbrev drop := specialMove q (Dom.one hm.away_le)

lemma drop_rot (g : GLq.K q) :
    rot q m g ≫ drop hm = drop hm := by
  unfold rot drop specialMove
  rw [← xmap_comp, away_move_single hm g.property]

variable [Strata]
include hm

lemma fixed_closed (hx : x ∈ T q m) (hc : IsClosed {x}) (g : GLq.K q) :
    rot q m g x = x ↔ g.val ∈ K1 q (m.depth q) := by
  obtain ⟨x,rfl⟩ := exists_ofPt hc
  rw [rot, specialMove_ofPt, ofPt_injective.eq_iff]
  exact fixed_of_first hm g.property ((ofPt_mem_ordinary _).mp hx.1) hx.2

lemma fixed_k1 {g : GLq.K q} (hg : g.val ∈ K1 q (m.depth q))
    (hx : x ∈ T q m) : rot q m g x = x :=
  jac_eq _ (rot q m g).continuous (open_T ..)
    (fun _ hy hc => (fixed_closed hm hy hc _).mpr hg) x hx

lemma hit_T (hx : x ∈ O q m) :
    ∃ g, rot q m g x ∈ T q m := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (GLq.K q) (label x) 1
  exact ⟨g⁻¹,(specialMove_mem_ordinary ..).mpr hx, (label_move_K hm _ hx).trans
    (by rw [inv_inv]; exact hg)⟩

lemma surj_drop {z} (hz : z ∈ O q hm.away) :
    ∃ x ∈ T q m, drop hm x = z := by
  obtain ⟨x,rfl,e⟩ := lift_away_label hm 1 hz
  exact ⟨x,⟨(specialMove_mem_ordinary ..).mp hz,e⟩,rfl⟩

variable (hd : m.depth q = 1)
include hd

lemma rot_mem (hx : x ∈ T q m) (g : GLq.K q) :
    rot q m g x ∈ T q m ↔ g ∈ IW q := by
  change specialMove _ _ _ ∈ ordinary _ _ ∧ label (specialMove _ _ x) = 1 ↔ _
  rw [specialMove_mem_ordinary, and_iff_right hx.1, label_move_K hm g hx.1, hx.2,
    OL.smul_one_eq_one, hd]
  exact (IW q).inv_mem_iff

lemma rot_mem_iff {g : GLq.K q} (hg : g ∈ IW q) :
    rot q m g x ∈ T q m ↔ x ∈ T q m := by
  refine ⟨fun hx => ?_, fun hx => (rot_mem hm hd hx g).mpr hg⟩
  have e := (rot_mem hm hd hx g⁻¹).mpr (inv_mem hg)
  rw [← Scheme.Hom.comp_apply, ← rot_mul, mul_inv_cancel, rot_one] at e
  exact e

lemma orbit_spinner [Moves] (hx : x ∈ T q m) (hy : y ∈ T q m)
    (h : drop hm x = drop hm y) :
    ∃ r : ℕ, rot q m (spinner q ^ r) x = y := by
  obtain ⟨g,rfl⟩ := (specialMove_away_eq_iff hm x y).mp h
  obtain ⟨r,hr⟩ := exists_power_spinner ((rot_mem hm hd hx g).mp hy)
  refine ⟨r, ?_⟩
  conv_lhs => rhs; rw [← fixed_k1 hm (g := g * (spinner q ^ r)⁻¹) (by rwa [hd]) hx]
  rw [← Scheme.Hom.comp_apply, ← rot_mul, inv_mul_cancel_right]

/-- Fiber criterion for cyclic descent on the first piece. -/
lemma cycle_spinner [Moves] {z} (hz : z ∈ O q hm.away) (hc : IsClosed {z}) :
    ∃ x, Function.IsPeriodicPt (rot q m (spinner q)) (spinPeriod q) x ∧
      Set.BijOn (fun r : ℕ => (⇑(rot q m (spinner q)))^[r] x)
      (Set.Iio (spinPeriod q)) {y | drop hm y = z ∧ y ∈ T q m} := by
  obtain ⟨x,⟨hx,e⟩,hxc⟩ := nonempty_inter_closedPoints (surj_drop hm hz :
    (T q m ∩ drop hm ⁻¹' {z}).Nonempty)
    ((open_T ..).isLocallyClosed.inter (hc.preimage (drop hm).continuous).isLocallyClosed)
  have h (r) : Function.IsPeriodicPt (rot q m (spinner q)) r x ↔ spinPeriod q ∣ r := by
    change (⇑(rot q m (spinner q)))^[r] x = x ↔ _
    rw [← rot_pow, fixed_closed hm hx hxc, hd, spinner_pow]
  have hp := (h _).mpr (dvd_refl _)
  refine ⟨x,hp,fun r _ => ?_, ?_, fun y hy => ?_⟩
  · beta_reduce
    rw [← rot_pow]
    exact ⟨by rw [← Scheme.Hom.comp_apply, drop_rot]; exact e,
      (rot_mem hm hd hx _).mpr (pow_mem (spinner_mem _) r)⟩
  · have min := Nat.dvd_antisymm (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hp)
      ((h _).mp (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_refl _)))
    rw [← min]
    exact Function.iterate_injOn_Iio_minimalPeriod
  · obtain ⟨r,rfl⟩ := orbit_spinner hm hd hx hy.2 ((show drop hm x = z from e).trans hy.1.symm)
    refine ⟨_,Nat.mod_lt r spinPeriod_pos, ?_⟩
    rw [rot_pow]
    exact hp.iterate_mod_apply r

end OLGeo

namespace OLGeo

open AlgebraicGeometry CategoryTheory Arith.Local _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

variable {m : Lvl}

abbrev rotate (g : GLq.K q) (x : O q m) : O q m :=
  ⟨rot q m g x, (specialMove_mem_ordinary ..).mpr x.2⟩

lemma rotate_mul (g h) (x : O q m) : rotate (g*h) x = rotate h (rotate g x) := by
  unfold rotate
  exact Subtype.ext (by simp only [rot_mul, Scheme.Hom.comp_apply])

lemma rotate_one (x : O q m) : rotate 1 x = x :=
  Subtype.ext (by simp [rot_one])

variable {A : Type*} [AddCommGroup A]

abbrev LC (q : Nat.Primes) (m : Lvl) (A : Type*) := LocallyConstant (O q m) A

def chi : LC q m A →+ LC q m A where
  toFun f := f.indicator (clopen_T ..)
  map_zero' := LocallyConstant.ext fun _ => by
    rw [LocallyConstant.indicator_apply_eq_if]
    split <;> rfl
  map_add' f g := LocallyConstant.ext fun x => by
    simp only [LocallyConstant.add_apply, LocallyConstant.indicator_apply_eq_if]
    split
    · rfl
    · rw [add_zero]

open Classical in
lemma chi_apply (f : LC q m A) (x) :
    chi f x = if x.val ∈ T q m then f x else 0 :=
  by exact LocallyConstant.indicator_apply_eq_if (hU := clopen_T q m) ..

lemma chi_eq {f g : LC q m A} :
    chi f = chi g ↔ ∀ x : O q m, x.val ∈ T q m → f x = g x := by
  simp only [LocallyConstant.ext_iff, chi_apply]
  exact forall_congr' fun x => by split <;> simp_all

variable (A) [Strata] (hm : Safe q m)

def lines : Lines q (m.depth q) (LC q m A) where
  act g :=
    { toFun := fun f =>
        ⟨_, f.isLocallyConstant.comp_continuous (show Continuous (rotate g) from
          ((rot q m g).continuous.comp continuous_subtype_val).subtype_mk _)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  one f := LocallyConstant.ext fun x => congrArg f (rotate_one x)
  mul g h f := LocallyConstant.ext fun x => congrArg f (rotate_mul g h x)
  first := chi
  k1 hg f := chi_eq.mpr fun x hx => congrArg f (Subtype.ext (fixed_k1 hm hg hx))
  detect {f} h := by
    refine LocallyConstant.ext fun x => ?_
    obtain ⟨g,hg⟩ := hit_T hm x.2
    have e := DFunLike.congr_fun (h g⁻¹) (rotate g x)
    rw [chi_apply, ite_eq_left hg] at e
    change f (rotate g⁻¹ (rotate g x)) = 0 at e
    rwa [← rotate_mul, mul_inv_cancel, rotate_one] at e

variable {A}

lemma act_lc (g) (f : LC q m A) (x) :
    (lines A hm).act g f x = f (rotate g x) := rfl

def volLC : (Vol m (kBar q) → A) →+ LC q m A where
  toFun u := ⟨fun x => u (geoVol x.val),
    (geoVol_locallyConstant.comp_continuous continuous_subtype_val).comp u⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Strata] in
lemma volLC_apply (u : Vol m (kBar q) → A) (x) :
    volLC u x = u (geoVol x.val) := rfl

lemma invariant (u : Vol m (kBar q) → A) (g) :
    (lines A hm).act g (volLC u) = volLC u :=
  LocallyConstant.ext fun x => congrArg u (geoVol_single hm g.property x.val)

omit [Strata] in
lemma volume_only (f : LC q m A) :
    f ∈ Set.range volLC ↔ ∀ x y : O q m, geoVol x.val = geoVol y.val → f x = f y := by
  constructor
  · rintro ⟨u,rfl⟩
    exact fun _ _ h => congrArg u h
  · intro h
    obtain ⟨u,hu⟩ := (Function.factorsThrough_iff f).mp
      (show Function.FactorsThrough ⇑f (fun x => geoVol x.val) from h)
    exact ⟨u, LocallyConstant.ext (congrFun hu.symm)⟩

variable [Moves] (hd : m.depth q = 1)
include hd

lemma lc_descend (f : LC q m A)
    (h : chi ((lines A hm).act (spinner q) f) = chi f) :
    ∃ u, chi (volLC u) = chi f := by
  let n := hm.away
  have (ε : Vol m (kBar q)) : ∃ a, ∀ x : O q m, x.val ∈ T q m → geoVol x.val = ε → a = f x := by
    by_cases hn : ∃ y : O q m, geoVol y.val = ε
    swap
    · exact ⟨0, fun y _ h => (hn ⟨y,h⟩).elim⟩
    let η := ε.reduce hm.away_le
    obtain ⟨t,ht⟩ := QuasiSober.sober
      (isIrreducible_special (m := n) (by simp [n, Lvl.Safe.depth_away]) η)
      (isClopen_geoVol _).isClosed

    have spc (x : O q m) (h : geoVol x.val = ε) : t ⤳ drop hm x := by
      apply ht.specializes
      change geoVol (specialMove _ _ _) = _
      rw [specialMove, geoVol_move, map_one, one_smul, h]
    obtain ⟨y,hy⟩ := hn
    obtain ⟨z,hz,hzt⟩ := surj_drop hm
      ((spc y hy).mem_open (isOpen_ordinary ..) ((specialMove_mem_ordinary ..).mpr y.2))
    let z0 : O q m := ⟨z,hz.1⟩
    refine ⟨f z0, fun x hx ex => ?_⟩
    obtain ⟨w,hs,hw⟩ := (drop hm).isClosedMap.specializingMap
      (show drop hm z ⤳ drop hm x by rw [hzt]; exact spc x ex)
    have wo : w ∈ O q m := (specialMove_mem_ordinary _ _).mp
      (show drop hm w ∈ _ by rw [hw]; exact (specialMove_mem_ordinary ..).mpr x.2)
    let w0 : O q m := ⟨w,wo⟩
    have sw : z0 ⤳ w0 := Topology.IsInducing.subtypeVal.specializes_iff.mp hs
    have wz : w ∈ T q m := sw.mem_closed (clopen_T ..).isClosed hz
    have e : f z0 = f w0 := sw.mem_open (f.isLocallyConstant {f w0}) rfl
    obtain ⟨r,er⟩ := orbit_spinner hm hd hx wz hw.symm
    rw [e, show w0 = rotate (spinner q ^ r) x from Subtype.ext er.symm]
    clear er
    induction r with
    | zero => rw [pow_zero, rotate_one]
    | succ r ih =>
      rw [pow_succ, rotate_mul]
      exact (chi_eq.mp h (rotate _ x)
        ((rot_mem hm hd hx _).mpr (pow_mem (spinner_mem _) r))).trans ih
  choose u hu using this
  exact ⟨u, chi_eq.mpr fun _ hx => hu _ _ hx rfl⟩

variable [Model]

lemma lc_double : (lines A hm).Double volLC where
  depth := hd
  invariant g u := invariant hm u g
  mono := by
    intro u v e
    funext ε
    obtain ⟨x,rfl,hx,hl⟩ := exists_lab hm ε 1
    rw [← geoVol_ofPt]
    exact chi_eq.mp e ⟨ofPt x, (ofPt_mem_ordinary _).mpr hx⟩
      ⟨(ofPt_mem_ordinary _).mpr hx, (label_ofPt x).trans hl⟩
  commute g hg f := by
    ext x
    change chi _ x = chi f (rotate g x)
    rw [chi_apply, chi_apply]
    split
    · rename_i hx
      exact (ite_eq_left ((rot_mem hm hd hx _).mpr hg)).symm
    · rename_i hx
      exact (ite_eq_right (mt (rot_mem_iff hm hd hg).mp hx)).symm
  idemp f := chi_eq.mpr fun x hx => (chi_apply _ _).trans (ite_eq_left hx)
  cross f := by
    rw [← map_zero (lines A hm).first]
    refine chi_eq.mpr fun x hx => ?_
    change chi f (rotate _ x) = 0
    rw [chi_apply, ite_eq_right]
    exact mt (rot_mem hm hd hx _).mp wK_not_mem
  descend := lc_descend hm hd

lemma lc_piecewise (f : LC q m A)
    (h : ∀ g ∈ IW q, (lines A hm).act g f - f ∈ Set.range volLC)
    {x y : O q m} (e : geoVol x.val = geoVol y.val)
    (s : x.val ∈ T q m ↔ y.val ∈ T q m) : f x = f y := by
  obtain ⟨u,rfl⟩ := (lc_double hm hd).decompose f h
  change (volLC (u 1) + chi (volLC (u 0) - volLC (u 1))) x =
    (volLC (u 1) + chi (volLC (u 0) - volLC (u 1))) y
  simp only [LocallyConstant.add_apply, chi_apply, LocallyConstant.sub_apply, volLC_apply, e]
  congr 1
  classical
  exact if_congr s rfl rfl

omit [Moves] in
include hm in
lemma both (ε : Vol m (kBar q)) (P : Prop) :
    ∃ x : O q m, geoVol x.val = ε ∧ (x.val ∈ T q m ↔ P) := by
  obtain ⟨x,hx,ho,hl⟩ := exists_lab hm ε 1
  let y : O q m := ⟨ofPt x, (ofPt_mem_ordinary _).mpr ho⟩
  have hy : y.val ∈ T q m := ⟨y.2, (label_ofPt x).trans hl⟩
  have e : geoVol y.val = ε := (geoVol_ofPt x).trans hx
  by_cases hp : P
  · exact ⟨y,e,iff_of_true hy hp⟩
  · exact ⟨rotate (wK q) y, (geoVol_single hm (wK q).property _).trans e,
      iff_of_false (mt (rot_mem hm hd hy _).mp wK_not_mem) hp⟩

end OLGeo
end OAI.NumberTheory.Transcendence.Modularity.LLC

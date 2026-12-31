module

public import OAI.NumberTheory.Langlands.Digit.API

/-!
# Scalar digital contours
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands.Digit Function Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

/-- Cyclic register. -/
abbrev C (p n : ℕ) := ZMod (p ^ n)

variable {p n a b : ℕ}

/-- Read the first digits. -/
def trim (p : ℕ) (h : a ≤ n) : C p n →+ C p a :=
  (ZMod.castHom (pow_dvd_pow p h) _).toAddMonoidHom

lemma trim_int (h : a ≤ n) (i : ℤ) : trim p h (i : C p n) = i :=
  map_intCast (ZMod.castHom (pow_dvd_pow p h) _) _

lemma trim_surj (p) (h : a ≤ n) : Surjective (trim p h) := by
  intro x
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨i, trim_int h i⟩

structure Cut (n a b : ℕ) : Prop where
  add : a + b = n

namespace Cut

variable (h : Cut n a b)
include h

lemma le : a ≤ n := by have := h.add; omega

lemma le' : b ≤ n := by have := h.add; omega

/-- Cyclic injection at offset a. -/
def inc (p : ℕ) : C p b →+ C p n :=
  ZMod.lift _ ⟨(nsmulAddMonoidHom (p ^ a)).comp (Int.castAddHom _), by
    change p ^ a • ((↑(↑(p ^ b):ℤ)): C p n) = 0
    rw [nsmul_eq_mul, Int.cast_natCast, ←Nat.cast_mul, ←pow_add, h.add, ZMod.natCast_self]⟩

lemma inc_int (i : ℤ) : h.inc p i = p ^ a • (i : C p n) :=
  ZMod.lift_coe _ _ _

lemma inj (p) [Fact p.Prime] : Injective (h.inc p) := by
  have hp := (Fact.out : p.Prime).pos
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [inc_int, nsmul_eq_mul, ←Int.cast_natCast, ←Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, ←h.add,
    pow_add, Nat.cast_mul, mul_dvd_mul_iff_left (by positivity)]
  exact id

lemma inc_trim (x : C p n) : h.inc p (trim p h.le' x) = p ^ a • x := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [trim_int, inc_int]

lemma exact_inc (p) : Exact (h.inc p) (trim p h.le) := by
  intro x
  constructor
  · obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
    rw [trim_int, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨j, rfl⟩
    exact ⟨j, by rw [inc_int, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := trim_surj p h.le' x
    rw [inc_trim, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

def first (i : Fin a) : Fin n := i.castLE h.le

def last (i : Fin b) : Fin n := ⟨a + i, by have := h.add; omega⟩

lemma first_strict : StrictMono h.first := fun _ _ => id
lemma last_strict : StrictMono h.last := fun _ _ k => Nat.add_lt_add_left k a

lemma cases (i : Fin n) : i ∈ Set.range h.first ∨ i ∈ Set.range h.last := by
  rcases lt_or_ge i.val a with k | k
  · exact Or.inl ⟨⟨_, k⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - a, by have := h.add; omega⟩, Fin.ext (Nat.add_sub_of_le k)⟩

lemma sum {A : Type} [AddCommMonoid A] (f : Fin n → A) :
    (∑ i, f i) = ∑ i, f (h.first i) + ∑ i, f (h.last i) := by
  obtain ⟨rfl⟩ := h
  exact Fin.sum_univ_add f

end Cut

variable [Fact p.Prime]
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

/-- Uniform depth on a whole register (natural logarithm units). -/
def bar (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] (t : ℝ) : DRaw p D :=
  shift t (std p (DA p D))

lemma bar_anti : Antitone (bar p D) := fun _ _ h => shift_anti h
lemma bar_lat (t) : IsLat (bar p D t) := (isLat_std ..).shift t

lemma bar_map (t) {f : D →+ E} (h : Surjective f) :
    (bar p D t).map (DA.loc p f) = bar p E t := by
  rw [bar, map_shift, DA.map_std p h]; rfl

lemma bar_map_le (t) (f : D →+ E) :
    (bar p D t).map (DA.loc p f) ≤ bar p E t := by
  rw [bar, map_shift]
  exact shift_mono (map_std_le _)

lemma bar_comap [Finite E] [PPower p E] (t) {f : D →+ E} (h : Injective f) :
    (bar p E t).comap (DA.loc p f) = bar p D t := by
  rw [bar, comap_shift, DA.comap_std p h]; rfl

/-- One step generator. -/
def tread (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] (i : ℕ) (t : ℝ) :=
  (bar p D t).map (DA.loc p (nsmulAddMonoidHom (p ^ i)))

lemma tread_zero (t) : tread p D 0 t = bar p D t := by
  have e : nsmulAddMonoidHom 1 = AddMonoidHom.id D := AddMonoidHom.ext (one_smul ℕ)
  rw [tread, pow_zero, e, DA.loc_id, Submodule.map_id]

lemma tread_le (i t) : tread p D i t ≤ bar p D t := bar_map_le t _

lemma tread_anti (i) : Antitone (tread p D i) :=
  fun _ _ h => Submodule.map_mono (bar_anti h)

lemma tread_map (i t) {f : D →+ E} (h : Surjective f) :
    (tread p D i t).map (DA.loc p f) = tread p E i t := by
  have e : f.comp (nsmulAddMonoidHom (p ^ i)) = (nsmulAddMonoidHom (p ^ i)).comp f :=
    AddMonoidHom.ext (map_nsmul f _)
  rw [tread, ←Submodule.map_comp, ←DA.loc_comp, e, DA.loc_comp, Submodule.map_comp, bar_map t h]; rfl

lemma tread_top (i t) (h : n ≤ i) : tread p (C p n) i t = ⊥ := by
  have e : (nsmulAddMonoidHom (p ^ i) : C p n →+ _) = 0 :=
    AddMonoidHom.ext fun x =>
      PPower.kill_mono h (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  rw [tread, e, DA.loc_zero, Submodule.map_zero]

lemma bar_empty (t) : bar p (C p 0) t = ⊥ := by rw [←tread_zero, tread_top _ _ le_rfl]

lemma tread_inc (h : Cut n a b) (i t) :
    (tread p (C p b) i t).map (DA.loc p (h.inc p)) = tread p (C p n) (a + i) t := by
  rw [←tread_map _ _ (trim_surj p h.le'), tread, ←Submodule.map_comp, ←Submodule.map_comp,
    ←DA.loc_comp, ←DA.loc_comp]
  congr 3
  exact AddMonoidHom.ext fun x => by rw [pow_add]; exact (h.inc_trim _).trans (mul_smul ..).symm

/-- Scalar staircase, in the `p^i` filtration on any register. -/
def stair (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] (x : Fin n → ℝ) : DRaw p D :=
  ⨆ i : Fin n, tread p D i (x i)

namespace stair

variable (x y : Fin n → ℝ)

lemma stair_map {f : D →+ E} (h : Surjective f) :
    (stair p D x).map (DA.loc p f) = stair p E x := by
  simp only [stair, Submodule.map_iSup, tread_map _ _ h]

lemma tread_in (i : Fin n) : tread p D i (x i) ≤ stair p D x := le_iSup (fun j : Fin n => tread p D j (x j)) i

lemma anti : Antitone (stair p D (n:=n)) :=
  fun _ _ h => iSup_mono fun i => tread_anti _ (h i)

lemma sup : stair p D x ⊔ stair p D y = stair p D (x ⊓ y) :=
  le_antisymm (sup_le (anti inf_le_left) (anti inf_le_right)) (by
    refine iSup_le fun i => ?_
    rcases le_total (x i) (y i) with h | h
    · rw [Pi.inf_apply, inf_of_le_left h]; exact le_sup_of_le_left (tread_in x i)
    · rw [Pi.inf_apply, inf_of_le_right h]; exact le_sup_of_le_right (tread_in y i))

/-- Cyclic staircase. -/
abbrev cyclic (p : ℕ) [Fact p.Prime] (x : Fin n → ℝ) := stair p (C p n) x

lemma qshift_stair (q : ℚ) :
    qshift q (stair p D x) = stair p D (fun i => q * logP p + x i) := by
  rw [stair, qshift, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  change qshift q (tread ..) = _
  rw [tread, ←map_qshift, bar, qshift_shift]
  rfl

lemma stair_le {t} (h : ∀ i, t ≤ x i) : stair p D x ≤ bar p D t :=
  iSup_le fun i => (tread_le ..).trans (bar_anti (h i))

lemma le_cyclic {t} (h : ∀ i, x i ≤ t) : bar p (C p n) t ≤ cyclic p x := by
  cases n with
  | zero => rw [bar_empty]; exact bot_le
  | succ n =>
    exact (bar_anti (h 0)).trans ((tread_zero _).symm.le.trans (tread_in x 0))

lemma const (t) : cyclic p (fun _ : Fin n => t) = bar p (C p n) t :=
  le_antisymm (stair_le _ (fun _ => le_rfl)) (le_cyclic _ (fun _ => le_rfl))

lemma lat : IsLat (cyclic p x) := by
  obtain ⟨t, ht⟩ := (Set.finite_range x).bddAbove
  obtain ⟨s, hs⟩ := (Set.finite_range x).bddBelow
  exact ⟨s, t, le_cyclic x (fun i => ht (Set.mem_range_self i)), stair_le x (fun i => hs (Set.mem_range_self i))⟩

variable (h : Cut n a b)

lemma halves : cyclic p x =
    stair p (C p n) (x ∘ h.first) ⊔
      (cyclic p (x ∘ h.last)).map (DA.loc p (h.inc p)) := by
  have m : (cyclic p (x ∘ h.last)).map (DA.loc p (h.inc p)) =
      ⨆ i, tread p _ (h.last i) (x (h.last i)) := by
    rw [cyclic, stair, Submodule.map_iSup]
    exact iSup_congr fun i => tread_inc h _ _
  rw [m]
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (iSup_le fun i => tread_in x (h.first i))
    (iSup_le fun i => tread_in x (h.last i)))
  rcases h.cases i with ⟨j, rfl⟩|⟨j, rfl⟩
  · exact le_sup_of_le_left (tread_in (x ∘ h.first) j)
  · exact le_sup_of_le_right (le_iSup (fun j => tread p _ (h.last j) (x (h.last j))) j)

lemma cut_map :
    (cyclic p x).map (DA.loc p (trim p h.le)) = cyclic p (x ∘ h.first) := by
  have e : (trim p h.le).comp (h.inc p) = 0 :=
    AddMonoidHom.ext fun y => (h.exact_inc p _).mpr ⟨y, rfl⟩
  rw [halves x h, Submodule.map_sup, stair_map _ (trim_surj p _), ←Submodule.map_comp,
    ←DA.loc_comp, e, DA.loc_zero, Submodule.map_zero, sup_bot_eq]

lemma buffer (hx : Antitone x) : ∃ t, (∀ i, x (h.last i) ≤ t) ∧ (∀ i, t ≤ x (h.first i)) := by
  cases b with
  | zero =>
    obtain ⟨t, ht⟩ := (Set.finite_range x).bddBelow
    exact ⟨t, fun i => Fin.elim0 i, fun i => ht (Set.mem_range_self _)⟩
  | succ b =>
    exact ⟨x (h.last 0), fun i => hx (h.last_strict.monotone (Fin.zero_le i)),
      fun i => hx (show i.val ≤ a + 0 by omega)⟩

lemma cut_comap (hx : Antitone x) :
    (cyclic p x).comap (DA.loc p (h.inc p)) = cyclic p (x ∘ h.last) := by
  obtain ⟨t, ht, hf⟩ := buffer x h hx
  rw [halves x h]
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mp le_sup_right)
  intro z hz
  rw [Submodule.mem_comap, Submodule.mem_sup] at hz
  rcases hz with ⟨u, hu, _, ⟨v, hv, rfl⟩, e⟩
  refine (Submodule.sub_mem_iff_left _ hv).mp (le_cyclic _ ht ?_)
  rw [← bar_comap t (h.inj p), Submodule.mem_comap, map_sub, ←e, add_sub_cancel_right]
  exact stair_le _ hf hu

lemma splice (t) (ht : ∀ i, x (h.last i) ≤ t) (hf : ∀ i, t ≤ x (h.first i)) :
    cyclic p x =
      (cyclic p (x ∘ h.last)).map (DA.loc p (h.inc p)) ⊔
      (bar p (C p n) t ⊓ (cyclic p (x ∘ h.first)).comap (DA.loc p (trim p h.le))) := by
  rw [halves x h]
  have m := stair_map (p:=p) (x ∘ h.first) (trim_surj p h.le)
  refine le_antisymm (sup_le (le_sup_of_le_right (le_inf (stair_le _ hf)
    (Submodule.map_le_iff_le_comap.mp m.le))) le_sup_left) (sup_le le_sup_right ?_)
  rintro z ⟨hz, hz'⟩
  obtain ⟨y, hy, e⟩ := m.ge hz'
  rw [Submodule.mem_sup]
  refine ⟨_, hy, z - y, ?_, add_sub_cancel ..⟩
  have hh := DA.loc_exact p (h.exact_inc p)
  obtain ⟨w, hw⟩ := (hh (z - y)).mp (by rw [map_sub, e, sub_self])
  refine ⟨w, le_cyclic _ ht ?_, hw⟩
  rw [← bar_comap t (h.inj p), Submodule.mem_comap, hw]
  exact Submodule.sub_mem _ hz (stair_le _ hf hy)

variable [API]

lemma gap_cut (hx : Antitone x) (hy : Antitone y) :
    boxGap p (cyclic p x) (cyclic p y) =
      boxGap p (cyclic p (x ∘ h.first)) (cyclic p (y ∘ h.first)) +
      boxGap p (cyclic p (x ∘ h.last)) (cyclic p (y ∘ h.last)) := by
  rw [FiberFacts.gap_exact (DA.loc_exact p (h.exact_inc p)) (lat x) (lat y),
    cut_map _ h, cut_map _ h, add_comm]
  congr 1
  rw [show cyclic p x ⊔ cyclic p y = cyclic p (x ⊓ y) from sup x y,
    cut_comap _ h (hx.inf hy), cut_comap _ h hy,
    show cyclic p ((x ⊓ y) ∘ h.last) = cyclic p (x ∘ h.last) ⊔ cyclic p (y ∘ h.last)
      from (sup ..).symm]
  exact (fiber p _).gap_sup (lat _) (lat _)

lemma mass_one : (fiber p (DA p (C p 1))).mass = 1 := by
  change slope .. = _
  rw [slope_DA, C, Nat.card_eq_fintype_card, ZMod.card, pow_one]
  exact div_self (logP_pos p).ne'

omit [API] in
lemma one (x : Fin 1 → ℝ) : cyclic p x = bar p _ (x 0) :=
  (congrArg _ (show x = fun _ => x 0 from funext fun _ => congrArg x (Subsingleton.elim ..))).trans
    (const _)

lemma gap (hx : Antitone x) (hy : Antitone y) :
    boxGap p (cyclic p x) (cyclic p y) = ∑ i, max (y i - x i) 0 := by
  induction n with
  | zero =>
    obtain rfl : x = y := funext (fun i => Fin.elim0 i)
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (fiber p _).gap_self (lat _)
  | succ n ih =>
    let h : Cut (n + 1) n 1 := ⟨rfl⟩
    rw [gap_cut _ _ h hx hy, h.sum, ih _ _ (hx.comp_monotone h.first_strict.monotone)
      (hy.comp_monotone h.first_strict.monotone), Fin.sum_univ_one, one, one]
    let g := fiber p (DA p (C p 1))
    have e := g.gap_delta_delta_same g.valid_std (x (h.last 0)) (y (h.last 0))
    rw [show g.mass = 1 from mass_one, mul_one] at e
    exact congrArg (_+·) e

omit [API] in
lemma depth_induction (p : ℕ) [Fact p.Prime] {P : ℝ → Prop}
    (hc : IsClosed {t | P t}) (hq : ∀ q : ℚ, P (q * logP p)) (t : ℝ) : P t := by
  rw [←div_mul_cancel₀ t (logP_pos p).ne']
  exact Rat.denseRange_cast.induction_on (p:=fun s => P (s * logP p)) _
    (hc.preimage (continuous_id.mul continuous_const)) hq

lemma gap_shift (hx : Antitone x) (hy : Antitone y) (t : ℝ) :
    boxGap p (shift t (cyclic p x)) (cyclic p y) = ∑ i, max (y i - (t + x i)) 0 := by
  revert t
  refine depth_induction p ?_ ?_
  · exact isClosed_eq ((fiber p _).continuous_gap_delta (lat x) (lat y)) (by fun_prop)
  · intro q
    rw [shift_q, cyclic, qshift_stair]
    exact gap _ _ (antitone_const.add hx) hy

open MeasureTheory

/-- Scalar distance square via fiber integral and slope one. -/
lemma dSq (hx : Antitone x) (hy : Antitone y) :
    (fiber p _).dSq (cyclic p x) (cyclic p y) = ∑ i, (x i - y i) ^ 2 := by
  let g := fiber p (DA p (C p 1))
  let d (a : ℝ) := cyclic p (fun _ : Fin 1 => a)
  let c (a b t : ℝ) := g.gap (g.delta t (d a)) (d b)
  have ic a b : IntegrableOn (c a b) (Set.Ioi 0) :=
    g.integrableOn_gap_delta (lat _) (lat _) _
  have eq a b t : c a b t = max (b - (t + a)) 0 :=
    (gap_shift _ _ antitone_const antitone_const t).trans (Fin.sum_univ_one _)
  unfold Geometry.dSq
  trans 2 * ∫ t in Set.Ioi (0:ℝ), ∑ i, (c (x i) (y i) t + c (y i) (x i) t)
  · congr 1
    apply integral_congr_ae
    filter_upwards with t
    simp only [eq, Finset.sum_add_distrib]
    exact congrArg₂ _ (gap_shift _ _ hx hy t) (gap_shift _ _ hy hx t)
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change g.dSq (cyclic p _) (cyclic p _) = _
    rw [const, const]
    change g.dSq (g.delta _ g.std) (g.delta _ g.std) = _
    rw [g.dSq_delta_delta g.valid_std g.valid_std, g.dSq_self g.valid_std, show g.mass = 1 from mass_one]
    ring
  · exact fun _ _ => (ic ..).add (ic ..)

end stair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

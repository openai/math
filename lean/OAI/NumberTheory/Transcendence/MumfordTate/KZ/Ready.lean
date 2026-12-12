module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Preparation on a cube

We prepare real functions by expressing them as a Laurent monomial
times a nowhere-vanishing unit on the closed cube. For our application,
in the convergent-integral case we want to extract a section in a smooth
affine variety: hence we ask more of the unit, a certificate of regularity
in terms of implicit polynomial equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

abbrev BoxSpace (n : ℕ) := Fin n → ℝ

/-- Open cube. -/
def box {n : ℕ} : Set (BoxSpace n) := Set.univ.pi fun _ => Ioo 0 1

/-- Closed cube. -/
def tile {n : ℕ} : Set (BoxSpace n) := Set.univ.pi fun _ => Icc 0 1

variable {n m : ℕ}

lemma mem_box {x : BoxSpace n} : x ∈ box ↔ ∀ i, x i ∈ Ioo 0 1 := by simp [box]

lemma mem_tile {x : BoxSpace n} : x ∈ tile ↔ ∀ i, x i ∈ Icc 0 1 := mem_univ_pi

lemma box_pos {x : BoxSpace n} (hx : x ∈ box) (i : Fin n) : 0 < x i := ((mem_box.mp hx) i).1

lemma open_box : IsOpen (@box n) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

lemma compact_tile : IsCompact (@tile n) := isCompact_univ_pi fun _ => isCompact_Icc

lemma closure_box : closure (@box n) = tile := by
  simp only [box, closure_pi_set, closure_Ioo zero_ne_one, tile]

lemma box_tile : @box n ⊆ tile := closure_box ▸ subset_closure

lemma half_box : (fun _ => 1 / 2) ∈ @box n := mem_box.mpr fun _ => by norm_num

lemma ne_box : (@box n).Nonempty := ⟨_, half_box⟩

lemma connected_box : IsConnected (@box n) :=
  (convex_pi fun _ _ => convex_Ioo (𝕜 := ℝ) 0 1).isConnected ne_box

lemma connected_tile : IsConnected (@tile n) := closure_box ▸ connected_box.closure

/-- Transfer of a closed predicate. -/
lemma from_box {E : Type*} [TopologicalSpace E] {f : BoxSpace n → E} {p : E → Prop}
    (hf : ContinuousOn f tile) (hp : IsClosed {y | p y})
    (h : ∀ x ∈ box, p (f x)) : ∀ x ∈ tile, p (f x) := by
  have hclosed := hf.preimage_isClosed_of_isClosed compact_tile.isClosed hp
  have sub : @tile n ⊆ tile ∩ f ⁻¹' {y | p y} := by
    conv_lhs => rw [← closure_box]
    exact closure_minimal (by exact fun x hx => ⟨box_tile hx, h x hx⟩) hclosed
  exact fun x hx => (sub hx).2

/-! ## Implicit regularity -/

open MvPolynomial in
/-- Functions on the closed cube, generated from the coordinates by taking
continuous simple roots of polynomial equations. -/
inductive Gate : (BoxSpace n → ℝ) → Prop
  | coord (i : Fin n) : Gate (fun x => x i)
  | root {f} {ι : Type} [Finite ι]
      (a : ι → BoxSpace n → ℝ) (ha : ∀ i, Gate (a i))
      (hf : ContinuousOn f tile)
      (P : MvPolynomial (Option ι) ℚ)
      (hs : ∀ x ∈ tile,
        let g := fun y : ℝ => aeval (fun i => i.elim y (fun j => a j x)) P
        g (f x) = 0 ∧ deriv g (f x) ≠ 0) :
      Gate f

namespace Gate
open MvPolynomial

variable {f g : BoxSpace n → ℝ}

lemma cont (hf : Gate f) : ContinuousOn f tile := by
  cases hf with
  | coord => exact (continuous_apply _).continuousOn
  | root => assumption

lemma comp (hf : Gate f) {v : BoxSpace m → BoxSpace n}
    (hv : ∀ i, Gate (fun x => v x i)) (ht : MapsTo v tile tile) : Gate (f ∘ v) := by
  induction hf with
  | coord i => exact hv i
  | root a _ hc P hs ih =>
    exact root _ ih (hc.comp (continuousOn_pi.mpr fun i => (hv i).cont) ht) P fun x hx =>
      hs _ (ht hx)

lemma congr (hf : Gate f) (h : EqOn f g tile) : Gate g := by
  refine root (fun _ : Unit => f) (fun _ => hf) (hf.cont.congr h.symm)
    (X none - X (some ())) ?_
  intro x hx
  simp [h hx]

lemma rat (r : ℚ) : @Gate n (fun _ => r) := by
  refine root (fun _ : Empty => 0) (fun i => i.elim) continuousOn_const
    (X none - C r) ?_
  intro x hx
  simp

lemma add (hf : Gate f) (hg : Gate g) : Gate (fun x => f x + g x) := by
  refine root (fun i : Bool => if i then g else f) (by rintro (_|_) <;> assumption)
    (hf.cont.add hg.cont) (X none - (X (some false) + X (some true))) ?_
  intro x hx
  simp

lemma mul (hf : Gate f) (hg : Gate g) : Gate (fun x => f x * g x) := by
  refine root (fun i : Bool => if i then g else f) (by rintro (_|_) <;> assumption)
    (hf.cont.mul hg.cont) (X none - X (some false) * X (some true)) ?_
  intro x hx
  simp

lemma inv (hf : Gate f) (h : ∀ x ∈ tile, f x ≠ 0) : Gate (fun x => (f x)⁻¹) := by
  refine root (fun _ : Unit => f) (fun _ => hf) (hf.cont.inv₀ h)
    (X (some ()) * X none - 1) ?_
  intro x hx
  simp [h x hx]

lemma zero : @Gate n (fun _ => 0) := by simpa using rat (n := n) 0
lemma one : @Gate n (fun _ => 1) := by simpa using rat (n := n) 1

lemma neg (hf : Gate f) : Gate (fun x => -f x) := by simpa using (rat (-1)).mul hf

lemma pow (hf : Gate f) (d : ℕ) : Gate (fun x => f x ^ d) := by
  induction d with
  | zero => simpa using (one (n := n))
  | succ d ih => simpa only [pow_succ] using ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {a : ι → BoxSpace n → ℝ}
    (h : ∀ i ∈ s, Gate (a i)) : Gate (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

lemma prod {ι : Type*} {s : Finset ι} {a : ι → BoxSpace n → ℝ}
    (h : ∀ i ∈ s, Gate (a i)) : Gate (fun x => ∏ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (n := n))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)

lemma bdd (hf : Gate f) : ∃ C, ∀ x ∈ tile, |f x| ≤ C :=
  compact_tile.exists_bound_of_continuousOn hf.cont

lemma lower (hf : Gate f) (h : ∀ x ∈ tile, f x ≠ 0) : ∃ c > 0, ∀ x ∈ tile, c ≤ |f x| := by
  obtain ⟨x, hx, hmin⟩ :=
    compact_tile.exists_isMinOn connected_tile.nonempty hf.cont.abs
  exact ⟨|f x|, abs_pos.mpr (h x hx), fun _ hy => hmin hy⟩

end Gate

lemma sign_or {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (h : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) := by
  by_contra! hn
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := hn
  obtain ⟨x, hx, hx0⟩ := hs.intermediate_value ha hb hf ⟨hfa, hfb⟩
  exact h x hx hx0

/-! ## Laurent monomials -/

def laur (d : Fin n → ℤ) (x : BoxSpace n) : ℝ := ∏ i, x i ^ d i

lemma laur_pos (d : Fin n → ℤ) {x : BoxSpace n} (hx : x ∈ box) : 0 < laur d x :=
  Finset.prod_pos (fun i _ => zpow_pos (box_pos hx i) _)

@[simp] lemma laur_zero (x : BoxSpace n) : laur 0 x = 1 := by simp [laur]

lemma laur_single (i : Fin n) (k : ℤ) (x : BoxSpace n) :
    laur (Pi.single i k) x = x i ^ k := by
  unfold laur
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]

lemma laur_neg (d : Fin n → ℤ) (x : BoxSpace n) :
    laur (-d) x = (laur d x)⁻¹ := by simp [laur]

lemma laur_add (d e : Fin n → ℤ) {x : BoxSpace n} (hx : x ∈ box) :
    laur (d+e) x = laur d x * laur e x := by
  unfold laur
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (box_pos hx i).ne' _ _

lemma laur_gate {d : Fin n → ℤ} (hd : 0 ≤ d) : Gate (laur d) := by
  apply Gate.prod
  intro i _
  have h : 0 ≤ d i := hd i
  rw [← Int.toNat_of_nonneg h]
  simp only [zpow_natCast]
  exact (Gate.coord i).pow _

/-- Lower bound on each line in direction `i`, witnessing a pole.
This is convenient for detecting divergence by Fubini, and indeed
will be the divergence certificate we search for. -/
def Pole (f : BoxSpace n → ℝ) : Prop :=
  ∃ i, ∀ x ∈ box, ∃ c > 0, ∀ y ∈ box, (∀ j ≠ i, y j = x j) →
    c / y i ≤ |f y|

lemma laur_pole {d : Fin n → ℤ} (hd : ¬ 0 ≤ d) : Pole (laur d) := by
  change ¬ ∀ i, 0 ≤ d i at hd
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  refine ⟨i, fun x hx =>
    ⟨∏ j ∈ Finset.univ.erase i, x j ^ d j,
     Finset.prod_pos fun j _ => zpow_pos (box_pos hx j) _, ?_⟩⟩
  intro y hy he
  rw [abs_of_pos (laur_pos d hy), laur,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), div_eq_inv_mul]
  apply mul_le_mul
  · rw [← zpow_neg_one]
    exact zpow_le_zpow_right_of_le_one₀ (box_pos hy i) (mem_box.mp hy i).2.le (by omega)
  · exact le_of_eq (Finset.prod_congr rfl fun j hj => by rw [he j (Finset.mem_erase.mp hj).1])
  · exact Finset.prod_nonneg fun j _ => zpow_nonneg (box_pos hx j).le _
  · exact zpow_nonneg (box_pos hy i).le _

lemma Pole.unbdd {f : BoxSpace n → ℝ} (hp : Pole f) (C : ℝ)
    (h : ∀ x ∈ box, |f x| ≤ C) : False := by
  obtain ⟨i, hp⟩ := hp
  obtain ⟨c, hc, hb⟩ := hp _ half_box
  have hb' (t) (ht : t ∈ Ioo (0:ℝ) 1) : c ≤ C * t := by
    let y : BoxSpace n := fun j => if j = i then t else 1 / 2
    have hy : y ∈ box := mem_box.mpr fun j => by
      by_cases e : j = i
      · simpa [y, e] using ht
      · simp [y, e]; norm_num
    have := (hb y hy fun _ hj => ite_eq_right hj).trans (h y hy)
    apply (div_le_iff₀ ht.1).mp
    simpa [y] using this
  have : closure (Ioo (0:ℝ) 1) ⊆ {t | c ≤ C * t} :=
    closure_minimal hb' (isClosed_le (by fun_prop) (by fun_prop))
  rw [closure_Ioo zero_ne_one] at this
  have : c ≤ C * 0 := this ⟨le_rfl, zero_le_one⟩
  exact hc.not_ge (by simpa using this)

/-! ## Prepared functions -/

def Order (d : Fin n → ℤ) (f : BoxSpace n → ℝ) : Prop :=
  ∃ u, Gate u ∧ (∀ x ∈ tile, u x ≠ 0) ∧ (∀ x ∈ box, f x = laur d x * u x)

/-- Zero or prepared, with some order vector. -/
def Ready (f : BoxSpace n → ℝ) : Prop :=
  (∀ x ∈ box, f x = 0) ∨ ∃ d, Order d f

variable {f g : BoxSpace n → ℝ} {d e : Fin n → ℤ}

namespace Order

lemma ready (hf : Order d f) : Ready f := .inr ⟨_, hf⟩

lemma ne (hf : Order d f) {x} (hx : x ∈ box) : f x ≠ 0 := by
  obtain ⟨u, _, hn, h⟩ := hf
  rw [h x hx]
  exact mul_ne_zero (laur_pos d hx).ne' (hn _ (box_tile hx))

lemma congr (hf : Order d f) (h : EqOn f g box) : Order d g := by
  obtain ⟨u, a, b, c⟩ := hf
  exact ⟨u, a, b, fun x hx => (h hx).symm.trans (c x hx)⟩

lemma mul (hf : Order d f) (hg : Order e g) :
    Order (d+e) (fun x => f x * g x) := by
  obtain ⟨u, hu, hun, heu⟩ := hf
  obtain ⟨v, hv, hvn, hev⟩ := hg
  refine ⟨_, hu.mul hv, fun x hx => mul_ne_zero (hun x hx) (hvn x hx), fun x hx => ?_⟩
  dsimp only
  rw [heu x hx, hev x hx, laur_add d e hx]
  ring

lemma inv (hf : Order d f) : Order (-d) (fun x => (f x)⁻¹) := by
  obtain ⟨u, hu, hn, he⟩ := hf
  exact ⟨_, hu.inv hn, fun x hx => inv_ne_zero (hn x hx),
    fun x hx => by simp [he x hx, laur_neg, mul_comm]⟩

lemma open_gate (hf : Order d f) (hd : 0 ≤ d) :
    ∃ g, Gate g ∧ EqOn f g box := by
  obtain ⟨u, hu, _, he⟩ := hf
  exact ⟨_, (laur_gate hd).mul hu, fun _ hx => he _ hx⟩

lemma pole (hf : Order d f) (hd : ¬ 0 ≤ d) : Pole f := by
  obtain ⟨u, hu, hn, he⟩ := hf
  obtain ⟨a, ha, hl⟩ := hu.lower hn
  obtain ⟨i, hi⟩ := laur_pole hd
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨c, hc, h⟩ := hi x hx
  refine ⟨c * a, mul_pos hc ha, fun y hy heq => ?_⟩
  rw [he y hy, abs_mul, mul_div_right_comm]
  exact mul_le_mul (h y hy heq) (hl _ (box_tile hy)) ha.le (abs_nonneg _)

lemma bdd (hf : Order d f) (hd : 0 ≤ d) : ∃ C, ∀ x ∈ box, |f x| ≤ C := by
  obtain ⟨g, hg, he⟩ := hf.open_gate hd
  obtain ⟨C, h⟩ := hg.bdd
  exact ⟨C, fun x hx => by rw [he hx]; exact h _ (box_tile hx)⟩

end Order

namespace Ready

lemma ne_or_zero (hf : Ready f) :
    (∀ x ∈ box, f x ≠ 0) ∨ (∀ x ∈ box, f x = 0) :=
  hf.elim Or.inr (fun ⟨_, h⟩ => .inl fun _ => h.ne)

lemma congr (hf : Ready f) (he : EqOn f g box) : Ready g :=
  hf.elim (fun h => .inl fun x hx => (he hx).symm.trans (h x hx))
    (fun ⟨_, h⟩ => (h.congr he).ready)

lemma unit (hf : Gate f) (hn : ∀ x ∈ tile, f x ≠ 0) : Ready f :=
  Order.ready (d := 0) ⟨f, hf, hn, by simp⟩

lemma rat (r : ℚ) : @Ready n (fun _ => r) := by
  by_cases h : r = 0
  · left; simp [h]
  · exact unit (.rat r) fun _ _ => by simpa using h

lemma one : @Ready n (fun _ => 1) := by simpa using rat (n := n) 1

lemma monomial (d : Fin n → ℤ) : Ready (laur d) :=
  Order.ready (d := d) ⟨_, Gate.one, fun _ _ => one_ne_zero, by simp⟩

lemma coord (i : Fin n) : Ready (fun x => x i) :=
  (monomial (Pi.single i 1)).congr (fun x _ => by simp [laur_single])

lemma mul (hf : Ready f) (hg : Ready g) : Ready (fun x => f x * g x) := by
  rcases hf with h|⟨d, h⟩
  · left; intro x hx; simp [h x hx]
  rcases hg with k|⟨e, k⟩
  · left; intro x hx; simp [k x hx]
  exact (h.mul k).ready

lemma neg (hf : Ready f) : Ready (fun x => -f x) := by simpa using (rat (-1)).mul hf

lemma inv (hf : Ready f) : Ready (fun x => (f x)⁻¹) := by
  rcases hf with h|⟨d, h⟩
  · left; intro x hx; simp [h x hx]
  exact h.inv.ready

lemma div (hf : Ready f) (hg : Ready g) : Ready (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

lemma pow (hf : Ready f) (k : ℕ) : Ready (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (one (n := n))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma zpow (hf : Ready f) (k : ℤ) : Ready (fun x => f x ^ k) := by
  cases k with
  | ofNat k => exact hf.pow k
  | negSucc k => exact (hf.pow (k+1)).inv

lemma prod {ι : Type*} {s : Finset ι} {a : ι → BoxSpace n → ℝ}
    (h : ∀ i ∈ s, Ready (a i)) : Ready (fun x => ∏ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (n := n))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)

lemma sign (hf : Ready f) :
    (∀ x ∈ box, 0 < f x) ∨ (∀ x ∈ box, f x < 0) ∨ (∀ x ∈ box, f x = 0) := by
  rcases hf with h|⟨d, u, hu, hn, he⟩
  · exact .inr (.inr h)
  rcases sign_or connected_tile.isPreconnected hu.cont hn with h | h
  · left; intro x hx; rw [he x hx]
    exact mul_pos (laur_pos d hx) (h _ (box_tile hx))
  · right; left; intro x hx; rw [he x hx]
    exact mul_neg_of_pos_of_neg (laur_pos d hx) (h _ (box_tile hx))

lemma abs (hf : Ready f) : Ready (fun x => |f x|) := by
  rcases hf.sign with h|h|h
  · exact hf.congr fun x hx => (abs_of_pos (h x hx)).symm
  · exact hf.neg.congr fun x hx => (abs_of_neg (h x hx)).symm
  · left; intro x hx; simp [h x hx]

lemma gate_or_pole (hf : Ready f) : (∃ g, Gate g ∧ EqOn f g box) ∨ Pole f := by
  rcases hf with h|⟨d, h⟩
  · exact .inl ⟨_, Gate.zero, fun x hx => h x hx⟩
  by_cases hd : 0 ≤ d
  · exact .inl (h.open_gate hd)
  · exact .inr (h.pole hd)

lemma gate (hf : Ready f) {C : ℝ} (h : ∀ x ∈ box, |f x| ≤ C) :
    ∃ g, Gate g ∧ EqOn f g box :=
  hf.gate_or_pole.resolve_right (fun hp => hp.unbdd C h)

lemma comp (hf : Ready f) {v : BoxSpace m → BoxSpace n}
    (hv : ∀ i, Ready (fun x => v x i)) (ht : MapsTo v box box) :
    Ready (f ∘ v) := by
  rcases hf with h|⟨d, u, hu, hn, he⟩
  · exact .inl fun x hx => h _ (ht hx)
  -- The monomial factor pulls back to a product of powers of ready functions.
  have hm : Ready (laur d ∘ v) :=
    Ready.prod (s := Finset.univ) fun i _ => (hv i).zpow (d i)
  -- `v` implicitly maps the closed cube into the closed cube.
  choose w hw hew using fun i => (hv i).gate (C := 1) fun x hx => by
    simpa [abs_of_pos (box_pos (ht hx) i)] using (mem_box.mp (ht hx) i).2.le
  let w' : BoxSpace m → BoxSpace n := fun x i => w i x
  have heq : EqOn v w' box := fun x hx => funext fun i => hew i hx
  have ht' : ∀ x ∈ tile, w' x ∈ tile :=
    from_box (p := (· ∈ tile))
      (continuousOn_pi.mpr fun i => (hw i).cont)
      compact_tile.isClosed
      fun _ hx => heq hx ▸ box_tile (ht hx)
  refine (hm.mul (unit (hu.comp (v := w') hw (fun x => ht' x))
    (fun x hx => hn _ (ht' x hx)))).congr ?_
  intro x hx
  simp only [Function.comp_apply, ← heq hx, he _ (ht hx)]

/-- Addition without cancellation in size. -/
lemma add (hf : Ready f) (hg : Ready g) {C : ℝ}
    (hle : ∀ x ∈ box, |g x| ≤ |f x|)
    (h : ∀ x ∈ box, |f x| ≤ C * |f x + g x|) :
    Ready (fun x => f x + g x) := by
  rcases hf.ne_or_zero with hn|hz
  · obtain ⟨q, hq, he⟩ := (hg.div hf).gate (C := 1) fun x hx => by
      simp only [abs_div]
      exact (div_le_one (abs_pos.mpr (hn x hx))).mpr (hle x hx)
    have he' (x) (hx : x ∈ box) : f x * (1 + q x) = f x + g x := by
      rw [← he hx, mul_add, mul_one, mul_div_cancel₀ _ (hn x hx)]
    have hb : ∀ x ∈ tile, 1 ≤ C * |1 + q x| := by
      apply from_box (p := (1 ≤ C * |1 + ·|)) hq.cont
        (isClosed_le continuous_const (by fun_prop))
      intro x hx
      apply le_of_mul_le_mul_left _ (abs_pos.mpr (hn x hx))
      rw [mul_one, mul_left_comm, ← abs_mul, he' x hx]
      exact h x hx
    refine (hf.mul (unit (Gate.one.add hq) ?_)).congr (fun x hx => he' x hx)
    intro x hx h0
    apply (zero_lt_one' ℝ).not_ge
    simpa [show 1 + q x = 0 from h0] using hb x hx
  · exact hg.congr fun x hx => by simp [hz x hx]

end Ready

/-! ## Roots after ramification -/

/-- Root of the absolute value. -/
def rad (k : ℕ) (x : ℝ) : ℝ := |x| ^ (k : ℝ)⁻¹

lemma rad_pow {k : ℕ} (hk : k ≠ 0) (x : ℝ) : rad k x ^ k = |x| :=
  Real.rpow_inv_natCast_pow (abs_nonneg x) hk

lemma rad_pos (k : ℕ) {x : ℝ} (hx : x ≠ 0) : 0 < rad k x :=
  Real.rpow_pos_of_pos (abs_pos.mpr hx) _

lemma rad_nonneg (k : ℕ) (x : ℝ) : 0 ≤ rad k x := Real.rpow_nonneg (abs_nonneg x) _

lemma rad_mul (k : ℕ) (x y : ℝ) : rad k (x*y) = rad k x * rad k y := by
  rw [rad, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
  rfl

lemma rad_of_pow {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : 0 ≤ x) : rad k (x^k) = x := by
  rw [rad, abs_of_nonneg (pow_nonneg hx _), Real.pow_rpow_inv_natCast hx hk]

lemma rad_zero {k : ℕ} (hk : k ≠ 0) : rad k 0 = 0 := by simp [rad, hk]

open MvPolynomial in
lemma Gate.rad_comp (hf : Gate f) (hn : ∀ x ∈ tile, f x ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    Gate (fun x => rad k (f x)) := by
  have ha : Gate (fun x => |f x|) := by
    rcases sign_or connected_tile.isPreconnected hf.cont hn with h|h
    · exact hf.congr fun x hx => (abs_of_pos (h x hx)).symm
    · exact hf.neg.congr fun x hx => (abs_of_neg (h x hx)).symm
  refine Gate.root (fun _ : Unit => _) (fun _ => ha)
    (ha.cont.rpow_const (fun _ _ => .inr (by positivity)))
    (X none ^ k - X (some ())) ?_
  intro x hx
  simp [rad_pow hk, hk, (rad_pos k (hn x hx)).ne']

def ram (k : ℕ) (x : BoxSpace n) : BoxSpace n := fun i => x i ^ k

lemma ram_box {k : ℕ} (hk : k ≠ 0) : MapsTo (ram k) (@box n) box :=
  fun _ hx => mem_box.mpr fun i =>
    ⟨pow_pos (box_pos hx i) _, pow_lt_one₀ (box_pos hx i).le (mem_box.mp hx i).2 hk⟩

lemma ram_ready (k : ℕ) (i : Fin n) : Ready (fun x => ram k x i) := (Ready.coord i).pow _

lemma laur_ram (d : Fin n → ℤ) (k : ℕ) (x : BoxSpace n) :
    laur d (ram k x) = laur d x ^ k := by
  rw [laur, laur, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [ram]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]

lemma Ready.ram_rad (hf : Ready f) {k N : ℕ} (hd : k ∣ N) (hN : N ≠ 0) :
    Ready (fun x => rad k (f (ram N x))) := by
  have hk : k ≠ 0 := ne_zero_of_dvd_ne_zero hN hd
  rcases hf with h|⟨d, u, hu, hn, he⟩
  · left; intro x hx
    simp [h _ (ram_box hN hx), rad_zero hk]
  · have hr : Ready (fun x => rad k (u (ram N x))) :=
      (Ready.unit (hu.rad_comp hn hk) (fun x hx => (rad_pos k (hn x hx)).ne')).comp
        (ram_ready N) (ram_box hN)
    obtain ⟨l, rfl⟩ := hd
    refine (((Ready.monomial d).pow l).mul hr).congr ?_
    intro x hx
    dsimp only
    rw [he _ (ram_box hN hx), rad_mul, laur_ram, pow_mul',
      rad_of_pow hk (pow_nonneg (laur_pos d hx).le _)]

end OAI.NumberTheory.Transcendence.Rect

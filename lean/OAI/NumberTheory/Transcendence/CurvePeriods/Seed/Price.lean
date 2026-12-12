module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.ShapePrice
public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# Resource calculus

We work with four-site tensors and the common `Tensor.TP` price predicate.
The resource conditions record the kinds of price bounds, targeting data,
etc. that can be composed to establish the hypotheses of a robust price
obstruction during descent.

* Price upper bound: preserved by local maps, additive on tensor products
  as a budget; includes the gathering bound by bringing all legs to site B.
* `Passive`: a bounded-size integral resource counted at a price upper bound.
* `Starts`: a way to initiate with nearly as much true price as the budget,
  certified by degenerating to a product of copy labels.

This file gives compositional rules for these conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Shape

open OAI.NumberTheory.Transcendence.Tensor hiding tmul tpi

/-! ## Product size and gathering -/

variable {L : ℕ} {X Y X' Y' : Shape} {I : Type} [Fintype I]

def Fits (X : Shape) (s : ℝ) : Prop :=
  (Fintype.card X.Idx : ℝ) ≤ Real.exp s

theorem Fits.mono {s t : ℝ} (h : Fits X s) (hst : s ≤ t) : Fits X t :=
  le_trans h (Real.exp_le_exp.mpr hst)

theorem Fits.prod {s t : ℝ} (h : Fits X s) (k : Fits Y t) : Fits (X.prod Y) (s + t) := by
  rw [Fits, card_prod_idx, Nat.cast_mul, Real.exp_add]
  exact mul_le_mul h k (by positivity) (by positivity)

theorem fits_pi [DecidableEq I] {D : I → Shape} {s : I → ℝ}
    (h : ∀ i, Fits (D i) (s i)) :
    Fits (pi D) (∑ i, s i) := by
  rw [Fits, card_pi_idx, Nat.cast_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h i)

theorem fits_unit : Fits unitFmt 0 := by simp [Fits]

theorem legs_nonempty :
    Nonempty X.Idx ↔ Nonempty X.W ∧ Nonempty X.A ∧ Nonempty X.B ∧ Nonempty X.C := by
  simp [Idx]

theorem prod_nonempty (hX : Nonempty X.Idx) (hY : Nonempty Y.Idx) :
    Nonempty (X.prod Y).Idx :=
  hX.elim fun x => hY.elim fun y => ⟨pair x y⟩

theorem gather_nonneg (X : Shape) : 0 ≤ X.gather :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (bits_nonneg _))
    (bits_nonneg _)) (mul_nonneg (by norm_num) (bits_nonneg _))

theorem gather_unit : gather unitFmt = 0 := by
  simp only [gather, bits_subsingleton]
  ring

theorem gather_prod (hX : Nonempty X.Idx) (hY : Nonempty Y.Idx) :
    (X.prod Y).gather = X.gather + Y.gather := by
  obtain ⟨_, _, _, _⟩ := legs_nonempty.mp hX
  obtain ⟨_, _, _, _⟩ := legs_nonempty.mp hY
  simp only [gather, bits_prod]
  ring

theorem gather_pi [DecidableEq I] {D : I → Shape} (h : ∀ i, Nonempty (D i).Idx) :
    (pi D).gather = ∑ i, (D i).gather := by
  have : ∀ i, Nonempty (D i).W := fun i => (legs_nonempty.mp (h i)).1
  have : ∀ i, Nonempty (D i).A := fun i => (legs_nonempty.mp (h i)).2.1
  have : ∀ i, Nonempty (D i).C := fun i => (legs_nonempty.mp (h i)).2.2.2
  simp only [gather, bits_pi, Finset.sum_add_distrib, Finset.mul_sum]

theorem idx_bits (hX : Nonempty X.Idx) :
    bits X.Idx = bits X.W + bits X.A + bits X.B + bits X.C := by
  obtain ⟨_, _, _, _⟩ := legs_nonempty.mp hX
  simp only [Idx, bits_prod, add_assoc]

theorem gather_le_bits (hX : Nonempty X.Idx) :
    X.gather ≤ 20 * bits X.Idx := by
  rw [gather, idx_bits hX]
  linarith only [bits_nonneg X.A, bits_nonneg X.B]

theorem exp_bits_bound (A : Type) [Fintype A] :
    (Fintype.card A : ℝ) ≤ Real.exp (bits A) := by
  apply le_trans (card_le_rpow_bits _)
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (bits_nonneg _) (by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)))

theorem exp_le_two_rpow {s t : ℝ} (ht : 0 ≤ t) (h : 2 * s ≤ t) :
    Real.exp s ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (le_trans (by linarith) (mul_le_mul_of_nonneg_right
    (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)) ht))

/-! ## Layout restriction and price bounds -/

variable {T T' : X.Idx → ℂ} {U : Y.Idx → ℂ} {s t p q : ℝ}

theorem Local.pure_kernel {R : Type} [CommSemiring R] (f : X.Local Y R) (L : ℕ) :
    ((layout L X).prod (layout L Y)).Pure (fun z => f.kernel z.1 z.2) := by
  unfold kernel
  refine Layout.Pure.mul (Layout.Pure.mul (Layout.Pure.mul
    (Layout.At.pure (s := siteW) ?_) (Layout.At.pure (s := siteA L) ?_))
    (Layout.At.pure (s := siteB) ?_)) (Layout.At.pure (s := siteC) ?_)
  · exact fun _ _ h => congrArg₂ f.w (h.1.1 rfl) (h.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.a (h.1.2.1 rfl) (h.2.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.b (h.1.2.2.1 rfl) (h.2.2.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.c (h.1.2.2.2 rfl) (h.2.2.2.2 rfl)

/-- Our coordinate restrictions are tensor-layout restrictions.
(Sites happen to be distinct here; this direction doesn't need that.) -/
theorem Res.layout_res {R : Type} [CommSemiring R] {A : X.Idx → R} {B : Y.Idx → R}
    (h : Res A B) (L : ℕ) :
    (layout L X).Res A (layout L Y) B := by
  obtain ⟨f, rfl⟩ := h
  exact Layout.res_kernel A (f.pure_kernel L)

theorem Price.tp (h : Price L T p) : TP (layout L X) T p := h

theorem Price.mono (h : Price L T p) (hp : p ≤ q) : Price L T q :=
  h.tp.mono hp

theorem Price.congr (h : Price L T p) (e : ∀ x, T x = T' x) : Price L T' p :=
  h.tp.congr e

theorem Price.res (h : Price L T p) (k : Res T U) : Price L U p :=
  h.tp.res (k.layout_res L)

theorem Price.mul (h : Price L T p) (k : Price L T' q) : Price L (T * T') (p + q) :=
  h.tp.mul k.tp

theorem Price.smul (h : Price L T p) (c : ℂ) : Price L (c • T) p :=
  h.tp.smul c

theorem Price.prod (h : Price L T p) (k : Price L U q) :
    Price L (tmul T U) (p + q) :=
  (h.tp.tmul k.tp).pull (f := split X Y) (fun s x y => (layout_split L X Y s x y).mp)

theorem Price.pi [DecidableEq I] {D : I → Shape} {A : ∀ i, (D i).Idx → ℂ} {c : I → ℝ}
    (h : ∀ i, Price L (A i) (c i)) :
    Price L (tpi A) (∑ i, c i) :=
  (TP.tpi (fun i => (h i).tp)).pull (f := splitPi D) (fun s x y => (layout_splitPi L D s x y).mp)

theorem Price.zero (L : ℕ) (X : Shape) (p : ℝ) : Price L (0 : X.Idx → ℂ) p :=
  TP.zero (layout L X) p

theorem Price.const (L : ℕ) (X : Shape) (c : ℂ) : Price L (fun _ : X.Idx => c) 0 :=
  TP.const (layout L X) c

variable {J : Type}

open Classical in
theorem price_edge [Finite J] {a b : Plane} {f g : X.Idx → J}
    (hf : (layout L X).At a f) (hg : (layout L X).At b g) :
    Price L (fun x => if f x = g x then 1 else 0) (dist a b * bits J) :=
  (tp_wire a b J).pull (hf.local_atom.prod hg.local_atom)

theorem atW (L : ℕ) (X : Shape) (f : X.W → J) :
    (layout L X).At siteW (fun x => f x.1) :=
  fun _ _ h => congrArg f (h.1 rfl)

theorem atA (L : ℕ) (X : Shape) (f : X.A → J) :
    (layout L X).At (siteA L) (fun x => f x.2.1) :=
  fun _ _ h => congrArg f (h.2.1 rfl)

theorem atB (L : ℕ) (X : Shape) (f : X.B → J) :
    (layout L X).At siteB (fun x => f x.2.2.1) :=
  fun _ _ h => congrArg f (h.2.2.1 rfl)

theorem atC (L : ℕ) (X : Shape) (f : X.C → J) :
    (layout L X).At siteC (fun x => f x.2.2.2) :=
  fun _ _ h => congrArg f (h.2.2.2 rfl)

section mesh
variable (L : ℕ) (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]

theorem price_mesh : Price L (meshTensor WA WB AB BC)
    ((19 + 1.11 * Pace.bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC) := by
  let M := mesh WA WB AB BC
  have h₁ := price_edge (atW L M Prod.fst) (atA L M Prod.fst)
  have h₂ := price_edge (atW L M Prod.snd) (atB L M (fun x => x.2.1))
  have h₃ := price_edge (atA L M Prod.snd) (atB L M Prod.fst)
  have h₄ := price_edge (atB L M (fun x => x.2.2)) (atC L M id)
  rw [dist_WB] at h₂
  rw [dist_AB, one_mul] at h₃
  rw [dist_BC] at h₄
  have h₀ := h₁.mono (mul_le_mul_of_nonneg_right (dist_WA_le L) (bits_nonneg _))
  refine (((h₀.mul h₂).mul h₃).mul h₄).congr fun x => ?_
  classical
  simp only [Pi.mul_apply, id_eq, meshTensor, meshTensorOver, ite_mul, one_mul, zero_mul, ite_and]

theorem passive_mesh : Passive L (meshTensor WA WB AB BC)
    (2 * (bits WA + bits WB + bits AB + bits BC))
    ((19 + 1.11 * Pace.bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC) where
  card := by
    rw [show 2 * (bits WA + bits WB + bits AB + bits BC) =
      (bits WA + bits WB) + ((bits WA + bits AB) +
        ((bits AB + (bits WB + bits BC)) + bits BC)) by ring]
    simp only [Idx, mesh, Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    gcongr <;> apply exp_bits_bound
  norm x := by
    apply le_trans _ (Real.one_le_exp (by
      have := bits_nonneg WA; have := bits_nonneg WB
      have := bits_nonneg AB; have := bits_nonneg BC
      positivity))
    unfold meshTensor meshTensorOver
    split <;> simp
  integer x := by unfold meshTensor meshTensorOver; split <;> simp
  price := price_mesh L WA WB AB BC

end mesh

/-- Select coordinates at three sites; form linear combinations at B. -/
theorem res_combine_B {R : Type} [CommSemiring R] {A : X.Idx → R} {B : Y.Idx → R}
    (w : Y.W → X.W) (a : Y.A → X.A) (b : Y.B → X.B → R) (c : Y.C → X.C)
    (h : ∀ y, B y = ∑ i, b y.2.2.1 i * A (w y.1, a y.2.1, i, c y.2.2.2)) :
    Res A B := by
  classical
  let f : X.Local Y R := .mk
    (fun i j => if i = w j then 1 else 0)
    (fun i j => if i = a j then 1 else 0)
    (fun i j => b j i)
    (fun i j => if i = c j then 1 else 0)
  refine ⟨f, funext fun y => ?_⟩
  simp [h, act, Fintype.sum_prod_type, Local.kernel, f, ite_mul, mul_ite]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

/-- The three-leg gather protocol. -/
theorem res_gather (T : X.Idx → ℂ) : Res (meshTensor Unit X.W X.A X.C) T := by
  classical
  refine res_combine_B (fun x => ((), x)) (fun x => ((), x))
    (fun b p => T (p.2.1, p.1, b, p.2.2)) id ?_
  rintro ⟨w, a, b, c⟩
  simp [meshTensor, meshTensorOver, ite_and, Fintype.sum_prod_type]

theorem price_gather (L : ℕ) (T : X.Idx → ℂ) : Price L T X.gather := by
  have h := (price_mesh L Unit X.W X.A X.C).res (res_gather T)
  rw [bits_subsingleton Unit, mul_zero, zero_add] at h
  exact h

/-! ## Passive resources -/

namespace Passive

theorem fits (h : Passive L T s p) : Fits X s := h.card

theorem mono (h : Passive L T s p) (hst : s ≤ t) (hp : p ≤ q) :
    Passive L T t q where
  card := h.fits.mono hst
  norm x := (h.norm x).trans (Real.exp_le_exp.mpr hst)
  integer := h.integer
  price := h.price.mono hp

theorem prod (h : Passive L T s p) (k : Passive L U t q) :
    Passive L (tmul T U) (s+t) (p+q) where
  card := h.fits.prod k.fits
  norm x := by
    rw [tmul, norm_mul, Real.exp_add]
    exact mul_le_mul (h.norm _) (k.norm _) (norm_nonneg _) (Real.exp_pos _).le
  integer _ := mul_mem (h.integer _) (k.integer _)
  price := h.price.prod k.price

theorem pi [DecidableEq I] {D : I → Shape} {A : ∀ i, (D i).Idx → ℂ} {s c : I → ℝ}
    (h : ∀ i, Passive L (A i) (s i) (c i)) :
    Passive L (tpi A) (∑ i, s i) (∑ i, c i) where
  card := fits_pi (fun i => (h i).fits)
  norm x := by
    rw [tpi, norm_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i).norm _)
  integer _ := prod_mem (fun i _ => (h i).integer _)
  price := Price.pi (fun i => (h i).price)

theorem unit (L : ℕ) : Passive L one 0 0 where
  card := fits_unit
  norm _ := by simp [one]
  integer _ := one_mem _
  price := Price.const _ _ _

end Passive

/-! ## Starting certificates -/

/-- A convenient class of targets, hitting the price of gathering. -/
def Full (L : ℕ) (T : X.Idx → ℂ) : Prop :=
  IsTarget (layout L X) T X.gather

namespace Full

theorem target (h : Full L T) : IsTarget (layout L X) T X.gather := h

theorem nonempty (h : Full L T) : Nonempty X.Idx := h.target.nonempty

theorem prod (h : Full L T) (k : Full L U) : Full L (tmul T U) := by
  rw [Full, gather_prod h.nonempty k.nonempty]
  exact (h.target.prod k.target).reindex (split X Y) (layout_split L X Y) (fun _ => rfl)

theorem pi [DecidableEq I] {D : I → Shape} {A : ∀ i, (D i).Idx → ℂ}
    (h : ∀ i, Full L (A i)) : Full L (tpi A) := by
  rw [Full, gather_pi (fun i => (h i).nonempty)]
  exact (IsTarget.pi (fun i => (h i).target)).reindex (splitPi D)
    (layout_splitPi L D) (fun _ => rfl)

theorem unit (L : ℕ) : Full L one := by
  rw [Full, gather_unit]
  have h := IsTarget.wire siteB siteB Unit
  rw [dist_self, zero_mul] at h
  apply h.reindex ⟨fun _ => ((), ()), fun _ => ((), (), (), ()),
    fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
  · intro _ x y
    rw [Subsingleton.elim x y]
    simp
  · intro _
    simp [wire, one]

end Full

theorem Deg.ne_zero (h : Deg T U) (hu : U ≠ 0) : T ≠ 0 := by
  intro h0
  suffices U ∈ ({0} : Set (Y.Idx → ℂ)) from hu this
  apply closure_minimal _ isClosed_singleton h
  rintro _ ⟨f, rfl⟩
  simp [h0, funext_iff, act]

theorem res_interchange {R : Type} [CommSemiring R]
    (A : X.Idx → R) (B : Y.Idx → R) (C : X'.Idx → R) (D : Y'.Idx → R) :
    Res (tmul (tmul A B) (tmul C D)) (tmul (tmul A C) (tmul B D)) :=
  res_pull
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun _ => mul_mul_mul_comm ..)

theorem res_pair_pi [DecidableEq I] {R : Type} [CommSemiring R] {D E : I → Shape}
    (A : ∀ i, (D i).Idx → R) (B : ∀ i, (E i).Idx → R) :
    Res (tmul (tpi A) (tpi B)) (tpi (fun i => tmul (A i) (B i))) := by
  apply res_pull
    (fun x => (fun i => (x i).1, fun i => (x i).2))
    (fun x => (fun i => (x i).1, fun i => (x i).2))
    (fun x => (fun i => (x i).1, fun i => (x i).2))
    (fun x => (fun i => (x i).1, fun i => (x i).2))
  intro y
  rw [tpi]
  simp only [tmul, tpi, Finset.prod_mul_distrib]
  rfl

namespace Starts

theorem ne_zero (h : Starts L T s p) : T ≠ 0 := by
  obtain ⟨_, cat, _, _, _, _, _, hf, _, hd⟩ := h
  rintro rfl
  exact hd.ne_zero hf.ne_zero (by funext; simp [tmul])

theorem nonempty (h : Starts L T s p) : Nonempty X.Idx := by
  by_contra! he
  exact h.ne_zero (Subsingleton.elim ..)

theorem mono (h : Starts L T s p) (hst : s ≤ t) (hpq : p ≤ q) :
    Starts L T t q := by
  obtain ⟨K, cat, c, hc, Z, V, hf, hfull, hb, hd⟩ := h
  exact ⟨K, cat, c, hc.mono hst le_rfl, Z, V, Fits.mono hf hst, hfull,
    le_trans (sub_le_sub_left hpq _) hb, hd⟩

theorem of_deg (h : Starts L U s p) (hd : Deg T U)
    (hb : X.gather - q ≤ Y.gather - p) : Starts L T s q := by
  obtain ⟨K, cat, c, hc, Z, V, hf, hfull, hb', hd'⟩ := h
  exact ⟨K, cat, c, hc, Z, V, hf, hfull, by linarith only [hb, hb'],
    (hd.prod (deg_refl _)).trans hd'⟩

theorem of_full (h : Full L T) (hs : 0 ≤ s) (hf : Fits X s) :
    Starts L T s 0 :=
  ⟨_, one, _, (Passive.unit L).mono hs le_rfl, _, T, hf, h, by simp, (res_unit T).deg⟩

theorem unit (L : ℕ) : Starts L one 0 0 :=
  of_full (Full.unit L) le_rfl fits_unit

theorem prod (h : Starts L T s p) (k : Starts L U t q) :
    Starts L (tmul T U) (s+t) (p+q) := by
  have he := gather_prod h.nonempty k.nonempty
  obtain ⟨_, cat, _, hc, _, V, hf, hv, hb, hd⟩ := h
  obtain ⟨_, cat', _, hc', _, V', hf', hv', hb', hd'⟩ := k
  refine ⟨_, tmul cat cat', _, hc.prod hc', _, tmul V V', Fits.prod hf hf',
    Full.prod hv hv', ?_, (res_interchange ..).deg.trans (hd.prod hd')⟩
  rw [he, gather_prod hv.nonempty hv'.nonempty]
  linarith only [hb, hb']

theorem pi [DecidableEq I] {D : I → Shape} {A : ∀ i, (D i).Idx → ℂ} {s p : I → ℝ}
    (h : ∀ i, Starts L (A i) (s i) (p i)) :
    Starts L (tpi A) (∑ i, s i) (∑ i, p i) := by
  have he := gather_pi (fun i => (h i).nonempty)
  choose K cat c hk using h
  choose Z V hv using fun i => (hk i).2
  refine ⟨_, tpi cat, _, Passive.pi (fun i => (hk i).1), _, tpi V, fits_pi (fun i => (hv i).1),
    Full.pi (fun i => (hv i).2.1), ?_, ?_⟩
  · rw [he, gather_pi (fun i => (hv i).2.1.nonempty),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => (hv i).2.2.1)
  · exact (res_pair_pi A cat).deg.trans (deg_pi (fun i => (hv i).2.2.2))

end Starts

/-! ## The ABC bypass protocol -/

/-- A direct A–C wire in parallel with a pair A–B and B–C.
Used in the *price saving* part of the seed argument. -/
theorem price_bypass (L : ℕ) {Pass AB BC : Type}
    [Fintype Pass] [Fintype AB] [Fintype BC]
    (dec : X.C → Pass → BC → ℂ)
    (mid : X.B → BC → AB → ℂ)
    (enc : X.A → Pass → AB → ℂ)
    (h : ∀ x, T x = ∑ i, ∑ j, dec x.2.2.2 i j * ∑ k, mid x.2.2.1 j k * enc x.2.1 i k) :
    Price L T (bits AB + 20 * bits BC + (21 - angleBudget L) * bits Pass) := by
  have base : TP ((((layout L X).prod (Layout.wire (siteA L) siteC Pass)).prod
      (Layout.wire siteB siteC BC)).prod (Layout.wire (siteA L) siteB AB))
      (fun z => dec z.1.1.1.2.2.2 z.1.1.2.2 z.1.2.2 *
        (mid z.1.1.1.2.2.1 z.1.2.1 z.2.2 * enc z.1.1.1.2.1 z.1.1.2.1 z.2.1)) 0 := by
    refine Layout.Pure.tp (Layout.Pure.mul (Layout.At.pure (s := siteC) ?_)
      (Layout.Pure.mul (Layout.At.pure (s := siteB) ?_) (Layout.At.pure (s := siteA L) ?_)))
    · exact fun _ _ e => congr (congrArg₂ dec (e.1.1.1.2.2.2 rfl) (e.1.1.2.2 rfl)) (e.1.2.2 rfl)
    · exact fun _ _ e => congr (congrArg₂ mid (e.1.1.1.2.2.1 rfl) (e.1.2.1 rfl)) (e.2.2 rfl)
    · exact fun _ _ e => congr (congrArg₂ enc (e.1.1.1.2.1 rfl) (e.1.1.2.1 rfl)) (e.2.1 rfl)
  have h' := base.trace.trace.trace
  rw [zero_add, dist_AB, one_mul, dist_BC, dist_AC] at h'
  exact h'.congr (fun x => by simp only [h, Finset.mul_sum])

/-! ## An exact-price network

Two payload wires AB, BC and a through-wire WC, as in the seed
bundle. Note W–B–C are collinear, so we aren't losing nominal
price by passing straight through.
-/

section freight
variable (AB BC WC : Type) [Fintype AB] [Fintype BC] [Fintype WC]

abbrev freightShape : Shape where
  W := WC
  A := AB
  B := AB × BC
  C := BC × WC

open Classical in
def freight (x : (freightShape AB BC WC).Idx) : ℂ :=
  if x.2.1 = x.2.2.1.1 ∧ x.2.2.1.2 = x.2.2.2.1 ∧ x.1 = x.2.2.2.2 then 1 else 0

theorem fits_freight {s : ℝ}
    (h : ((Fintype.card AB : ℝ) * Fintype.card BC * Fintype.card WC)^2 ≤ Real.exp s) :
    Fits (freightShape AB BC WC) s := by
  simp only [Fits, freightShape, Idx, Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq_of_le (by ring) h

variable [Nonempty AB] [Nonempty BC] [Nonempty WC]

omit [Nonempty AB] in
theorem gather_freight :
    (freightShape AB BC WC).gather = bits AB + 20 * bits BC + 40 * bits WC := by
  change 20 * bits WC + bits AB + 20 * bits (BC × WC) = _
  rw [bits_prod]
  ring

theorem full_freight (L : ℕ) : Full L (freight AB BC WC) := by
  have h :=
    ((IsTarget.wire (siteA L) siteB AB).prod (IsTarget.wire siteB siteC BC)).prod
      (IsTarget.wire siteW siteC WC)
  rw [dist_AB, one_mul, dist_BC, dist_WC] at h
  rw [Full, gather_freight]
  let e : (freightShape AB BC WC).Idx ≃ ((AB × AB) × BC × BC) × WC × WC := {
    toFun x := (((x.2.1, x.2.2.1.1), x.2.2.1.2, x.2.2.2.1), x.1, x.2.2.2.2)
    invFun x := (x.2.1, x.1.1.1, (x.1.1.2, x.1.2.1), x.1.2.2, x.2.2)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  refine h.reindex e ?_ ?_
  · intro z x y
    simp only [layout_rel, Layout.rel_prod, Layout.wire, Layout.rel_atom, e, Equiv.coe_fn_mk]
    simp only [Prod.ext_iff, forall_and]
    apply iff_of_eq
    ac_rfl
  · intro x
    classical
    simp only [freight, e, Equiv.coe_fn_mk, tmul_apply, wire, ite_and, ite_mul, one_mul,
      zero_mul]

end freight

/-! ## Width and sums -/

theorem width_layout (L : ℕ) (X : Shape) : Width (layout L X).supp 100 := by
  apply Width.subset _ (supp_layout L X)
  refine (width_quad ..).mono ?_
  rw [dist_AB, dist_BC, dist_comm siteC siteW, dist_WC]
  have h := dist_triangle siteW siteB (siteA L)
  rw [dist_WB, dist_comm siteB, dist_AB] at h
  linarith

theorem Price.sum {A : I → X.Idx → ℂ} (h : ∀ i, Price L (A i) p) :
    Price L (∑ i, A i) (p + 100 * bits I) :=
  (TP.sum (width_layout _ _) h).congr (fun _ => (Finset.sum_apply ..).symm)

theorem Price.sum_apply {A : I → X.Idx → ℂ} (h : ∀ i, Price L (A i) p) :
    Price L (fun x => ∑ i, A i x) (p + 100 * bits I) :=
  TP.sum (width_layout _ _) h

theorem Price.add (h : Price L T p) (k : Price L T' q) :
    Price L (T + T') (max p q + 100) :=
  h.tp.add k.tp (width_layout ..)

theorem Price.neg (h : Price L T p) : Price L (-T) p := h.tp.neg

theorem Price.sub (h : Price L T p) (k : Price L T' q) :
    Price L (T - T') (max p q + 100) :=
  h.tp.sub k.tp (width_layout ..)

/-! ## Degeneration to a face -/

open Filter Topology

/-- Torus degeneration retaining a face, specified here by the
weights on the three sites A, B, C. -/
theorem deg_face (a : X.A → ℝ) (c : X.C → ℝ) (cap : X.B → ℝ)
    (keep : ∀ x, T' x ≠ 0 → a x.2.1 + c x.2.2.2 = cap x.2.2.1 ∧ T x = T' x)
    (drop : ∀ x, T' x = 0 → T x ≠ 0 → a x.2.1 + c x.2.2.2 < cap x.2.2.1) :
    Deg T T' := by
  let weight (x : X.Idx) := a x.2.1 + c x.2.2.2 - cap x.2.2.1
  let family (t : ℝ) (x : X.Idx) := T x * (Real.exp (t * weight x) : ℂ)
  have lim : Tendsto family atTop (𝓝 T') := by
    rw [tendsto_pi_nhds]
    intro x
    dsimp only [family]
    by_cases hx : T' x = 0
    · rw [hx]
      by_cases hz : T x = 0
      · simp [hz]
      have neg : weight x < 0 := sub_neg.mpr (drop x hx hz)
      have lim0 : Tendsto (fun t => Real.exp (t * weight x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg neg)
      simpa only [Complex.ofReal_zero, mul_zero] using lim0.ofReal.const_mul (T x)
    · obtain ⟨hw, he⟩ := keep x hx
      simp [weight, hw, he]
  refine mem_closure_of_tendsto lim (Eventually.of_forall fun t => ?_)
  change Res T (family t)
  have h := res_select (Y := X) T id (fun _ => 1)
    id (fun i => Real.exp (t * a i)) id (fun i => Real.exp (t * -cap i))
    id (fun i => Real.exp (t * c i))
  simp only [id_eq, Prod.mk.eta, one_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← mul_add] at h
  simpa only [family, weight, sub_eq_add_neg, add_right_comm] using h

/-! ## A three-site resource

An equality label shared on WAB. The cost per bit is at most
20 + 0.555γ. We don't need to treat this label as a price-obstruction
target: instead it will be spent as the
"catalyst" payment to yield exact-price targets made out of wires.
-/

section
variable (M : Type) [Fintype M]

abbrev catalystShape : Shape where
  W := M
  A := M
  B := M
  C := Unit

open Classical in
def catalyst (x : (catalystShape M).Idx) : ℂ :=
  if x.1 = x.2.1 ∧ x.1 = x.2.2.1 then 1 else 0

theorem price_catalyst (L : ℕ) :
    Price L (catalyst M) ((20 + 0.555 * Pace.bend L) * bits M) := by
  have h := (tp_triple siteW (siteA L) siteB M).pull
    (((atW L (catalystShape M) id).local_atom).prod
      ((atA L (catalystShape M) id).local_atom.prod (atB L (catalystShape M) id).local_atom))
  apply h.mono
  apply mul_le_mul_of_nonneg_right _ (bits_nonneg M)
  rw [perim3, dist_AB, dist_comm siteB, dist_WB]
  linarith only [dist_WA_le L]

theorem passive_catalyst (L : ℕ) (hs : 0 ≤ s) (hf : (Fintype.card M : ℝ)^3 ≤ Real.exp s) :
    Passive L (catalyst M) s ((20 + 0.555 * Pace.bend L) * bits M) where
  card := by
    simp only [Idx, catalystShape, Fintype.card_prod, Fintype.card_unit, Nat.cast_mul, Nat.cast_one]
    exact le_of_eq_of_le (by ring) hf
  norm x := by
    apply le_trans _ (Real.one_le_exp hs)
    unfold catalyst; split <;> simp
  integer x := by unfold catalyst; split <;> simp
  price := price_catalyst M L

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Shape

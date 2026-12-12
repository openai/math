module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyBoundary
public import OAI.Algebra.DiscreteMoment
public import OAI.NumberTheory.PadicHodge.HodgeNumber

import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Degree inequality for weakly opposed filtrations

Disjointness on each graded filtrationDegree piece bounds the sum of the Hodge degrees.
Equality gives opposition on every graded piece.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
open Filter hiding map_inf
open Groups OAI.NumberTheory.PadicHodge OAI.Algebra.DiscreteMoment
open Function

variable {n m : Type}

abbrev CoordinateSubspace (n : Type) := Submodule ℂ (n → ℂ)

variable {W F G : Fil n}

/-! ## Rank profiles -/

/-- Ascending finite filtration. -/
structure FiniteIncreasingFiltration (W : Fil n) : Prop where
  mono : Monotone W
  bot : ∃ j, W j = ⊥
  top : ∃ j, W j = ⊤

lemma FiniteIncreasingFiltration.low (h : FiniteIncreasingFiltration W) : ∀ᶠ j in atBot, W j = ⊥ :=
  let ⟨_,e⟩ := h.bot
  eventually_atBot.mpr ⟨_, fun _ hl => bot_unique ((h.mono hl).trans e.le)⟩

lemma FiniteIncreasingFiltration.high (h : FiniteIncreasingFiltration W) : ∀ᶠ j in atTop, W j = ⊤ :=
  let ⟨_,e⟩ := h.top
  eventually_atTop.mpr ⟨_, fun _ hl => top_unique (e.ge.trans (h.mono hl))⟩

lemma FiniteIncreasingFiltration.pred (h : FiniteIncreasingFiltration W) (j : ℤ) : W (j-1) ≤ W j := h.mono (by omega)

/-- Reverse direction. -/
def reverseFiltration (F : Fil n) : Fil n := fun i => F (-i)

lemma finiteIncreasingFiltration_reverse (h : FiniteFiltration F) : FiniteIncreasingFiltration (reverseFiltration F) where
  mono _ _ hle := h.anti (neg_le_neg hle)
  bot := (Equiv.neg ℤ).surjective.exists.mp h.high
  top := (Equiv.neg ℤ).surjective.exists.mp h.low

lemma FiniteIncreasingFiltration.profile (h : FiniteIncreasingFiltration W) (S : CoordinateSubspace n) :
    Profile (fun j => hdim (S ⊓ W j)) (hdim S) where
  low := h.low.mono fun _ e => by simp [e]
  high := h.high.mono fun _ e => by simp [e]

/-- Degree of an ascending filtration, restricted to a subspace. -/
def filtrationDegree (W : Fil n) (S : CoordinateSubspace n) : ℤ := degree fun j => hdim (S ⊓ W j)

lemma hodgeNumber_eq_neg_degree (F : Fil n) (S : CoordinateSubspace n) : hodgeNumber F S = -filtrationDegree (reverseFiltration F) S := by
  unfold filtrationDegree degree moment
  rw [← finsum_neg_distrib]
  apply finsum_eq_of_bijective (fun i : ℤ => -i) (Equiv.neg ℤ).bijective
  intro i
  simp only [difference, reverseFiltration, neg_neg, neg_mul]
  rw [show -(-i-1) = i+1 by omega]
  rfl

lemma hodgeNumber_mono (f : FiniteFiltration F) (g : FiniteFiltration G) (S : CoordinateSubspace n)
    (le : ∀ i, hdim (S ⊓ F i) ≤ hdim (S ⊓ G i)) :
    SharpBound (hodgeNumber F S) (hodgeNumber G S) (∀ i, hdim (S ⊓ F i) = hdim (S ⊓ G i)) := by
  have h := degree_compare ((finiteIncreasingFiltration_reverse f).profile S) ((finiteIncreasingFiltration_reverse g).profile S) (fun _ => le _)
  rw [hodgeNumber_eq_neg_degree, hodgeNumber_eq_neg_degree]
  refine ⟨neg_le_neg h.le, neg_inj.trans (eq_comm.trans (h.eq_iff.trans ?_))⟩
  symm
  exact (Equiv.neg ℤ).surjective.forall

lemma hdim_le_iff_eq_of_le [Finite n] {A B : CoordinateSubspace n} (h : A ≤ B) :
    SharpBound (hdim A) (hdim B) (A = B) :=
  ⟨hdim_mono h, fun e => Submodule.eq_of_le_of_finrank_eq h (Int.ofNat_inj.mp e),
    congrArg hdim⟩

open Module in
lemma hdim_conjSub [Finite n] (W : CoordinateSubspace n) : hdim (conjSub W) = hdim W := by
  let e : (n → ℂ) ≃ₗ[ℝ] (n → ℂ) := starLinearEquiv ℝ
  let e' : conjSub W ≃ₗ[ℝ] W := e.ofSubmodule' (W.restrictScalars ℝ)
  have := e'.finrank_eq
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ W,
      Complex.finrank_real_complex] at this
  unfold hdim
  omega

lemma hodgeNumber_conjSub [Finite n] (F : Fil n) {S : CoordinateSubspace n} (hc : conjSub S = S) :
    hodgeNumber (fun i => conjSub (F i)) S = hodgeNumber F S := by
  rw [hodgeNumber_eq_neg_degree, hodgeNumber_eq_neg_degree]
  refine congrArg (fun f => -degree f) (funext fun i => ?_)
  rw [← hdim_conjSub (S ⊓ reverseFiltration F i), map_inf, hc]
  rfl

/-- Pullback filtration. -/
def pullbackFiltration [Fintype n] (J : Matrix m n ℂ) (F : Fil m) : Fil n :=
  fun i => (F i).comap J.mulVecLin

lemma FiniteIncreasingFiltration.comap [Fintype n] {W : Fil m} (h : FiniteIncreasingFiltration W)
    {J : Matrix m n ℂ} (inj : Injective J.mulVec) :
    FiniteIncreasingFiltration (pullbackFiltration J W) where
  mono _ _ le := Submodule.comap_mono (h.mono le)
  bot := h.bot.imp fun i hi => by
    rw [pullbackFiltration, hi]
    exact LinearMap.ker_eq_bot.mpr inj
  top := h.top.imp fun i hi => by rw [pullbackFiltration, hi]; rfl

lemma FiniteFiltration.comap [Fintype n] {F : Fil m} (h : FiniteFiltration F)
    {J : Matrix m n ℂ} (inj : Injective J.mulVec) :
    FiniteFiltration (pullbackFiltration J F) where
  anti _ _ le := Submodule.comap_mono (h.anti le)
  high := h.high.imp fun i hi => by
    rw [pullbackFiltration, hi]
    exact LinearMap.ker_eq_bot.mpr inj
  low := h.low.imp fun i hi => by rw [pullbackFiltration, hi]; rfl

/-! ## Weak opposition -/

/-- Opposition without spanning. -/
structure WeaklyOpposed (W F G : Fil n) : Prop where
  w : FiniteIncreasingFiltration W
  f : FiniteFiltration F
  g : FiniteFiltration G
  disjoint (j p q : ℤ) : p + q = j + 1 →
    (W (j-1) ⊔ (W j ⊓ F p)) ⊓ (W (j-1) ⊔ (W j ⊓ G q)) ≤ W (j-1)

lemma weaklyOpposed (h : IsOpposed W F G) : WeaklyOpposed W F G where
  w := ⟨h.monoW, h.botW, h.topW⟩
  f := ⟨h.antiF, h.botF, h.topF⟩
  g := ⟨h.antiG, h.botG, h.topG⟩
  disjoint := h.disjoint

lemma WeaklyOpposed.comap [Fintype n] {W F G : Fil m} (h : WeaklyOpposed W F G)
    {J : Matrix m n ℂ} (inj : Injective J.mulVec) :
    WeaklyOpposed (pullbackFiltration J W) (pullbackFiltration J F) (pullbackFiltration J G) where
  w := h.w.comap inj
  f := FiniteFiltration.comap h.f inj
  g := FiniteFiltration.comap h.g inj
  disjoint j p q eq := by
    simp only [pullbackFiltration, ← Submodule.comap_inf]
    refine le_trans ?_ (Submodule.comap_mono (h.disjoint j p q eq))
    conv_rhs => rw [Submodule.comap_inf]
    apply inf_le_inf <;>
      exact sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)

lemma weaklyOpposed_comap_rational [Fintype n] [Fintype m] [DecidableEq m] (H : MHS m)
    {J : Matrix m n ℂ} (inj : Injective J.mulVec) (rat : IsRationalPoint ℚ J) :
    WeaklyOpposed (pullbackFiltration J H.W) (pullbackFiltration J H.F) (fun i => conjSub (pullbackFiltration J H.F i)) := by
  simp_rw [pullbackFiltration, rat.conjSub_comap]
  exact (weaklyOpposed H.opposed).comap inj

/-! ## Degree inequality -/

/-- Spanning in an hodgeNumber_interval. -/
def SpansQuotient (V U X Y : CoordinateSubspace n) : Prop :=
  U ≤ V ⊔ U ⊓ X ⊔ U ⊓ Y

lemma finrank_opposed_interval [Finite n] {V U X Y : CoordinateSubspace n} (le : V ≤ U)
    (disj : (V ⊔ U ⊓ X) ⊓ (V ⊔ U ⊓ Y) ≤ V) :
    SharpBound (hdim (U ⊓ X) - hdim (V ⊓ X) + (hdim (U ⊓ Y) - hdim (V ⊓ Y)))
      (hdim U - hdim V) (SpansQuotient V U X Y) := by
  have meet := le_antisymm disj (le_inf le_sup_left le_sup_left)
  have d := hdim_modular (V ⊔ U ⊓ X) (V ⊔ U ⊓ Y)
  rw [meet, ← sup_assoc, sup_eq_left.mpr le_sup_left] at d
  have x := hdim_modular V (U ⊓ X)
  have y := hdim_modular V (U ⊓ Y)
  rw [← inf_assoc, inf_of_le_left le] at x y
  have dup : V ⊔ U ⊓ X ⊔ U ⊓ Y ≤ U := sup_le (sup_le le inf_le_left) inf_le_left
  have h := hdim_le_iff_eq_of_le dup
  refine ⟨by have := h.le; omega, Iff.trans ?_ (h.eq_iff.trans ⟨fun e => e.ge, le_antisymm dup⟩)⟩
  omega

lemma hodgeNumber_interval [Finite n] (f : FiniteFiltration F) (g : FiniteFiltration G)
    {V U : CoordinateSubspace n} (le : V ≤ U) (j : ℤ)
    (disj : ∀ p q, p + q = j + 1 → (V ⊔ U ⊓ F p) ⊓ (V ⊔ U ⊓ G q) ≤ V) :
    SharpBound ((hodgeNumber F U + hodgeNumber G U) - (hodgeNumber F V + hodgeNumber G V))
      (j * (hdim U - hdim V))
      (∀ p q, p + q = j + 1 → SpansQuotient V U (F p) (G q)) := by
  have a := (finiteIncreasingFiltration_reverse f).profile
  have b := (finiteIncreasingFiltration_reverse g).profile
  have c i := finrank_opposed_interval le (disj (-i) (-(-j-1-i)) (by omega))
  have h := degree_reflect ((a U).sub (a V)) ((b U).sub (b V)) j (fun i => (c i).le)
  rw [degree_sub (a U) (a V), degree_sub (b U) (b V), sub_add_sub_comm, neg_sub', neg_add,
    neg_add] at h
  simp only [hodgeNumber_eq_neg_degree, filtrationDegree]
  refine h.congr (Iff.trans (forall_congr' fun i => (c i).eq_iff) ?_)
  constructor
  · intro h p q hpq
    simpa only [neg_neg, show -(-j-1- -p) = q by omega] using h (-p)
  · intro h i; exact h _ _ (by omega)

lemma WeaklyOpposed.sharp [Finite n] (h : WeaklyOpposed W F G) (S : CoordinateSubspace n) :
    SharpBound (hodgeNumber F S + hodgeNumber G S) (filtrationDegree W S)
      (∀ j p q, p + q = j + 1 → SpansQuotient (S ⊓ W (j-1)) (S ⊓ W j) (F p) (G q)) := by
  let gap (U : CoordinateSubspace n) := hodgeNumber F U + hodgeNumber G U
  have pf : Profile (fun j => gap (S ⊓ W j)) (gap S) :=
    ⟨h.w.low.mono fun j e => by simp [e, gap, hodgeNumber_bot],
     h.w.high.mono fun j e => by simp [e]⟩
  apply degree_of_local pf (h.w.profile S)
  intro j
  refine hodgeNumber_interval h.f h.g (inf_le_inf le_rfl (h.w.pred j)) j ?_
  intro p q eq
  refine le_inf (inf_le_left.trans (sup_le inf_le_left (inf_le_left.trans inf_le_left)))
    (le_trans (inf_le_inf ?_ ?_) (h.disjoint j p q eq)) <;>
    exact sup_le_sup inf_le_right (inf_le_inf inf_le_right le_rfl)

lemma WeaklyOpposed.total [Finite n] (h : WeaklyOpposed W F G) :
    SharpBound (hodgeNumber F ⊤ + hodgeNumber G ⊤) (filtrationDegree W ⊤)
      (IsOpposed W F G) := by
  refine (h.sharp ⊤).congr ?_
  simp only [top_inf_eq]
  exact ⟨fun H => ⟨h.w.mono, h.f.anti, h.g.anti, h.w.bot, h.w.top, h.f.high, h.f.low,
    h.g.high, h.g.low, h.disjoint, H⟩, fun h' => h'.spanning⟩

lemma degree_eq_hodgeNumber_add_on_weight [Finite n] (h : IsOpposed W F G) (k : ℤ) :
    filtrationDegree W (W k) = hodgeNumber F (W k) + hodgeNumber G (W k) := by
  refine (((weaklyOpposed h).sharp (W k)).eq_iff.mpr ?_).symm
  intro j p q eq
  rcases le_or_gt j k with hj | hj
  · rw [inf_of_le_right (h.monoW hj),
      inf_of_le_right (h.monoW (show j-1 ≤ k by omega))]
    exact h.spanning j p q eq
  · rw [inf_of_le_left (h.monoW hj.le),
      inf_of_le_left (h.monoW (show k ≤ j-1 by omega))]
    exact le_sup_left.trans le_sup_left

lemma WeaklyOpposed.number_le [Finite n] (h : WeaklyOpposed W F (fun i => conjSub (F i)))
    {S : CoordinateSubspace n} (hc : conjSub S = S) :
    2 * hodgeNumber F S ≤ filtrationDegree W S := by
  simpa only [hodgeNumber_conjSub F hc, ← two_mul] using (h.sharp S).le

lemma WeaklyOpposed.total' [Finite n] (h : WeaklyOpposed W F (fun i => conjSub (F i))) :
    SharpBound (2 * hodgeNumber F ⊤) (filtrationDegree W ⊤)
      (IsOpposed W F (fun i => conjSub (F i))) := by
  simpa only [hodgeNumber_conjSub F (map_top conjSub), ← two_mul] using h.total

lemma degree_eq_two_mul_hodgeNumber [DecidableEq n] [Fintype n] (H : MHS n) (j : ℤ) :
    filtrationDegree H.W (H.W j) = 2 * hodgeNumber H.F (H.W j) := by
  rw [degree_eq_hodgeNumber_add_on_weight H.opposed, hodgeNumber_conjSub H.F (H.conjSub_W j), ← two_mul]

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Profiles
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Copying

Proves the algorithmic-looking rule about copying a label into a new set
of sites. This generalizes a mask trick from `Tensor.Flat` (and uses
degeneration). Say the symbol f is already readable on S. At the cost of
an agreement on the union of S with S' we can extend to S' **and** obtain
an independent agreement on S (thus a payback).

Write g for new symbol ports, u for ports for the independent agreement.
We want to test

    g j = f for all j in S',   u i = u b for all i in S

(b is a fixed site of S). Using Fourier expansion, an agreement on the union
lets us test *one* integer linear equation, say

    ∑ (g j - f) = ∑ (u i - u b).

(There's a constant log-size overhead which goes away with powering.)
Given this, a sum of local quantities also equals

    ∑ (g j - f)^2

since the equation and readability on S allow writing the cross term
locally. So test these squares for zero by degeneration, then similarly
test ∑ (u i - u b)^2.

Works even for general profiles (with their own label prices) having the
closure property. We'll apply to tight profiles. Conclude here all the rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter Topology

namespace Mask

variable {X : Type} {L : Layout Plane X} {v : Profile} {S : Finset Plane}

def Sep (L : Layout Plane X) (S : Finset Plane) (t : X → ℂ) (z : X → ℤ) : Prop :=
  ∃ f : S → X → ℤ, (∀ i : S, L.At i (f i)) ∧ ∀ x, t x ≠ 0 → z x = ∑ i, f i x

namespace Sep

variable {t : X → ℂ} {z z' : X → ℤ}

lemma mk {a : Plane} (ha : a ∈ S)
    (h : ∀ x y, t x ≠ 0 → t y ≠ 0 → L.rel a x y → z x = z y) :
    Sep L S t z := by
  let i : S := ⟨_, ha⟩
  let p : L.Leg a → ℤ := fun c => Classical.epsilon (fun b =>
    ∀ x, t x ≠ 0 → L.coord a x = c → z x = b)
  refine ⟨fun j x => if j = i then p (L.coord a x) else 0, ?_, ?_⟩
  · intro j x y he
    dsimp only
    split
    · subst j; rw [L.at_coord a x y he]
    · rfl
  · intro x hx
    rw [Finset.sum_ite_eq' _ i, ite_eq_left (Finset.mem_univ _)]
    refine Classical.epsilon_spec (p := fun b => ∀ y, t y ≠ 0 →
      L.coord a y = L.coord a x → z y = b) ⟨z x, ?_⟩ x hx rfl
    exact fun y hy he => h y x hy hx ((L.coord_eq_iff ..).mp he)

lemma congr (e : Sep L S t z) (h : ∀ x, t x ≠ 0 → z x = z' x) : Sep L S t z' := by
  obtain ⟨f, hf, he⟩ := e
  exact ⟨_, hf, fun x hx => (h x hx).symm.trans (he x hx)⟩

lemma sub (e : Sep L S t z) (e' : Sep L S t z') : Sep L S t (fun x => z x - z' x) := by
  obtain ⟨f, hf, he⟩ := e
  obtain ⟨g, hg, hg'⟩ := e'
  exact ⟨fun i x => f i x - g i x,
    fun i x y h => congrArg₂ _ (hf i x y h) (hg i x y h),
    fun x hx => by dsimp only; rw [he x hx, hg' x hx, Finset.sum_sub_distrib]⟩

lemma sum {I : Type} [Fintype I] {a : I → X → ℤ} (h : ∀ i, Sep L S t (a i)) :
    Sep L S t (fun x => ∑ i, a i x) := by
  choose f hf he using h
  exact ⟨fun i x => ∑ j, f j i x,
    fun i x y h => Finset.sum_congr rfl (fun j _ => hf j i x y h),
    fun x hx => (Finset.sum_congr rfl (fun j _ => he j x hx)).trans Finset.sum_comm⟩

variable [Finite X] [Nonempty X] {c : ℝ}

def cut (t : X → ℂ) (z : X → ℤ) (x : X) : ℂ := if z x = 0 then t x else 0

lemma cost_cut (e : Sep L S t z) (ht : Cost v L t c)
    (hn : S.Nonempty) {N : ℕ} [NeZero N] (hz : ∀ x, t x ≠ 0 → |z x| < N) :
    Cost v L (cut t z) (c + v.overhead S * Real.logb 2 N) := by
  obtain ⟨f, hf, he⟩ := e
  have := hn.to_subtype
  let g (p : X × (S → AddChar (ZMod N) ℂ)) := ∏ i, p.2 i (f i p.1)
  have hg : (L.prod (broadcast S _)).Pure g := by
    refine Layout.pure_prod fun i _ => Layout.At.pure (s := i.val) (fun p q h => ?_)
    rw [h.2 i rfl, hf i _ _ h.1]
  rw [show Real.logb 2 N = bits (AddChar (ZMod N) ℂ) by
    rw [bits_eq, AddChar.card_eq, ZMod.card]]
  refine (((ht.tmul' (Cost.share _ _)).mul_pure hg).contract.smul (N:ℂ)⁻¹).congr (fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, tmul_apply, mul_assoc, ← Finset.mul_sum]
  rw [Layout.sum_shared_mul (fun y => g (x, y))]
  by_cases hx : t x = 0
  · simp [hx, cut]
  have eg (χ : AddChar (ZMod N) ℂ) : g (x, fun _ => χ) = χ (z x) := by
    rw [he x hx, Int.cast_sum]
    change _ = χ.toMonoidHom (Multiplicative.ofAdd (∑ i, (↑(f i x) : ZMod N)))
    rw [ofAdd_sum, map_prod]; rfl
  have iff : (↑(z x) : ZMod N) = 0 ↔ z x = 0 :=
    ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
      (by have := abs_lt.mp (hz x hx); omega),
      fun h => by rw [h, Int.cast_zero]⟩
  simp_rw [eg, AddChar.sum_apply_eq_ite, iff, ZMod.card]
  unfold cut
  split
  · have hn' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp
  · simp

lemma limit_cut (e : Sep L S t z) (hv : v.Good)
    (ht : Cost v L t c) (hz : ∀ x, 0 ≤ z x) : Cost v L (cut t z) c := by
  let g (r : ℝ) (x : X) := t x * Real.exp (r * z x)
  have hg (r) : Cost v L (g r) c := by
    obtain ⟨f, hf, he⟩ := e
    have hp : L.Pure (fun x => ∏ i, Complex.exp (r * f i x)) :=
      Layout.pure_prod fun i _ => ((hf i).then_apply (fun x => Complex.exp (r * x))).pure
    refine (ht.mul_pure hp).congr (fun x => ?_)
    by_cases hx : t x = 0
    · simp [g, hx]
    simp [g, he x hx, Finset.mul_sum, Complex.exp_sum]
  have lim : Tendsto g atBot (𝓝 (cut t z)) := by
    refine tendsto_pi_nhds.mpr (fun x => ?_)
    rw [cut]
    split
    · rename_i h
      simp [g, h]
    rename_i h
    have p : 0 < (z x : ℝ) := Int.cast_pos.mpr ((hz x).lt_of_ne (Ne.symm h))
    have he : Tendsto (fun r => Real.exp (r * z x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const p)
    simpa [g] using he.ofReal.const_mul (t x)
  exact (Cost.closed hv L c).mem_of_tendsto lim (.of_forall hg)

end Sep

open Mask.Sep

def gap {I : Type} [Fintype I] (a : I → ℤ) (b : ℤ) := ∑ i, (a i - b)^2

section

variable {I : Type} [Fintype I] (a : I → ℤ) (b : ℤ)

lemma gap_nn : 0 ≤ gap a b := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gap_eq : gap a b = 0 ↔ ∀ i, a i = b := by
  rw [gap, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

lemma gap_formula :
    gap a b = (∑ i, (a i^2 - b^2)) - 2*b*∑ i, (a i - b) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end

variable [Finite X] [Nonempty X] {t : X → ℂ} {c : ℝ}

lemma mask (hv : v.Good) (ht : Cost v L t c) (hS : S.Nonempty) {T : Finset Plane}
    (f : X → ℤ) (g : T → X → ℤ) (u : S → X → ℤ) {H : ℕ} (hH : 0 < H)
    (hf : ∀ x, f x ∈ Set.Icc 0 (H:ℤ))
    (hg : ∀ i x, g i x ∈ Set.Icc 0 (H:ℤ))
    (hu : ∀ i x, u i x ∈ Set.Icc 0 (H:ℤ))
    (hr : readable L t f S)
    (hgl : ∀ i : T, L.At i (g i)) (hul : ∀ i : S, L.At i (u i)) :
    Cost v L (fun x => if (∀ j, g j x = f x) ∧ ∀ i j, u i x = u j x then t x else 0)
      (c + v.overhead (S ∪ T) * Real.logb 2 ((1+(S.card:ℝ)+T.card) * H)) := by
  obtain ⟨b⟩ := hS.to_subtype
  have ms (i : S) : (i : Plane) ∈ S ∪ T := Finset.mem_union_left _ i.property
  have mt (i : T) : (i : Plane) ∈ S ∪ T := Finset.mem_union_right _ i.property
  let a x := ∑ j, (g j x - f x)
  let d x := ∑ i, (u i x - u b x)
  let z x := a x - d x
  have ez : Sep L (S ∪ T) t z :=
    .sub (.sum fun j => .sub
      (.mk (mt j) fun x y _ _ => hgl j x y)
      (.mk (ms b) (hr _ b.property)))
      (.sum fun i => .sub
        (.mk (ms i) fun x y _ _ => hul i x y)
        (.mk (ms b) fun x y _ _ => hul b x y))
  let N := (1+S.card+T.card)*H
  have : NeZero N := ⟨by unfold N; positivity⟩
  have bd {p q} (hp : p ∈ Set.Icc (0:ℤ) H) (hq : q ∈ Set.Icc (0:ℤ) H) :
      |p - q| ≤ H := by
    rcases hp with ⟨_, _⟩
    rcases hq with ⟨_, _⟩
    rw [abs_le]; omega
  have hz (x) (_ : t x ≠ 0) : |z x| < N := by
    refine (abs_sub (a x) (d x)).trans_lt ((add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => bd (hg j x) (hf x)))
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => bd (hu i x) (hu b x)))).trans_lt ?_)
    simp [N]
    linarith only [hH]
  let y x := gap (fun j => g j x) (f x)
  have nz (x) (hx : cut t z x ≠ 0) : t x ≠ 0 ∧ a x = d x := by
    simp [cut, z, sub_eq_zero] at hx
    exact hx.symm
  have ey : Sep L (S ∪ T) (cut t z) y := by
    refine Sep.congr (z := fun x =>
      (∑ j, (g j x ^ 2 - f x ^ 2)) -
      ∑ i, (2*f x*u i x - 2*f x*u b x)) ?_ ?_
    · have mb (i : S) : Sep L (S ∪ T) (cut t z) (fun x => 2*f x*u i x) :=
        .mk (ms i) fun x q hx hq h => by
          rw [hul i _ _ h, hr _ i.property x q (nz x hx).1 (nz q hq).1 h]
      exact .sub (.sum fun j => .sub
        (.mk (mt j) fun _ _ _ _ h => by rw [hgl j _ _ h])
        (.mk (ms b) fun x q hx hq h => by rw [hr _ b.property x q (nz x hx).1 (nz q hq).1 h]))
        (.sum fun i => .sub (mb i) (mb b))
    · intro x hx
      simp_rw [← mul_sub, ← Finset.mul_sum]
      unfold y
      have h := (nz x hx).2
      unfold a d at h
      rw [gap_formula, ← h]
  let r x := gap (fun i => u i x) (u b x)
  have er : Sep L (S ∪ T) (cut (cut t z) y) r := by
    refine Sep.congr (z := fun x => ∑ i, (u i x ^ 2 - u b x ^ 2)) ?_ ?_
    · exact .sum fun i => .sub
        (.mk (ms i) fun _ _ _ _ h => by rw [hul i _ _ h])
        (.mk (ms b) fun _ _ _ _ h => by rw [hul b _ _ h])
    · intro x hx
      rw [cut] at hx
      split at hx
      next he =>
        have he' := (gap_eq _ _).mp he
        have hd : d x = 0 := by rw [← (nz x hx).2]; simp [a, he']
        unfold r
        unfold d at hd
        rw [gap_formula, hd, mul_zero, sub_zero]
      · contradiction
  rw [show (1+(S.card:ℝ)+T.card) * H = (N:ℝ) by simp [N]]
  refine (er.limit_cut hv (ey.limit_cut hv (ez.cost_cut ht ⟨_, ms b⟩ hz)
    (fun _ => gap_nn ..)) (fun _ => gap_nn ..)).congr ?_
  intro x
  have he : (∀ i j, u i x = u j x) ↔ ∀ i, u i x = u b x :=
    ⟨fun h i => h i b, fun h i j => (h i).trans (h j).symm⟩
  simp only [cut, r, y, gap_eq, he]
  split
  next hu =>
    split
    next hg =>
      have hz : z x = 0 := by simp [z, a, d, hu, hg]
      simp [hz, hu, hg]
    · exact (ite_eq_right fun h => by have := h.1; contradiction).symm
  · exact (ite_eq_right fun h => by have := h.2; contradiction).symm

lemma encode {A : Type} [Finite A] (R : Set A) (h n : ℕ) (hh : R.ncard ≤ h) :
    ∃ p : (Fin n → A) → ℤ, (∀ q, p q ∈ Set.Icc 0 (↑(h^n : ℕ) : ℤ)) ∧
      ∀ q q', (∀ i, q' i ∈ R) → (p q = p q' ↔ q = q') := by
  let := Fintype.ofFinite A
  obtain ⟨e⟩ : Nonempty ((Fin n → R) ↪ Fin (h^n)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hh
  refine ⟨fun q => if h' : ∀ i, q i ∈ R then ↑(e (fun i => ⟨_, h' i⟩)).val
    else ↑(h^n : ℕ), fun q => ?_, fun q q' hq => ⟨?_, by rintro rfl; rfl⟩⟩
  · dsimp only
    split <;> constructor <;> omega
  · dsimp only
    rw [dite_eq_left hq]
    split
    · intro he
      exact funext (fun i => congrArg Subtype.val (congrFun
        (e.injective (Fin.ext (Int.ofNat_inj.mp he))) i))
    · omega

lemma copy {A : Type} [Finite A] [Nonempty A] (hv : v.Good) (ht : Cost v L t c)
    {f : X → A} (hS : S.Nonempty) (hr : readable L t f S)
    {h : ℕ} (hh : (f '' Function.support t).ncard ≤ h) (T : Finset Plane) :
    Cost v (L.prod (broadcast T A)) (extended t f T)
      (c + (v.overhead (S ∪ T) - v.overhead S) * Real.logb 2 h) := by
  let R := f '' Function.support t
  rcases R.eq_empty_or_nonempty with he|hne
  · have hz (x) : t x = 0 := by
      by_contra hx
      have mem : f x ∈ R := ⟨x, hx, rfl⟩
      simp [he] at mem
    have e : extended t f T = 0 := by simp [extended, hz, funext_iff]
    rw [e]
    apply Cost.zero
  have hp : 0 < h := (hne.ncard_pos).trans_le hh
  refine Cost.of_forall (fun ε he => ?_)
  let D := 1 + (S.card:ℝ) + T.card
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (v.overhead (S ∪ T) * Real.logb 2 D / ε)))).exists
  have H : 0 < h ^ n := pow_pos hp _
  have : NeZero (h ^ n) := ⟨H.ne'⟩
  apply Cost.of_pow hn
  apply (Cost.payback S (Fin (h^n))).mp
  obtain ⟨p, hp', heq⟩ := encode R h n hh
  let Z := (Fin n → X × (T → A)) × (S → Fin (h^n))
  let M := ((L.prod (broadcast T A)).pow n).prod (broadcast S (Fin (h^n)))
  let a (x : Z) i := (x.1 i).1
  have ha : M.Local (L.pow n) a := fun _ _ _ e i => (e.1 i).1
  let f' (x : Z) := p (fun i => f (a x i))
  let g (j : T) (x : Z) := p (fun i => (x.1 i).2 j)
  let u (j : S) (x : Z) : ℤ := (x.2 j).val
  have hu (j : S) : M.At j (u j) :=
    fun x y h => by unfold u; rw [h.2 j rfl]
  have hg (j : T) : M.At j (g j) :=
    fun _ _ h => congrArg p <| funext (fun i => (h.1 i).2 j rfl)
  have nz (x) (hx : tpow t n (a x) ≠ 0) (i) : t (a x i) ≠ 0 :=
    fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hf : readable M (fun x => tpow t n (a x)) f' S :=
    fun j hj x y hx hy e => congrArg p (funext fun i =>
      hr j hj _ _ (nz x hx i) (nz y hy i) ((e.1 i).1))
  refine Cost.mono (Cost.congr
    (mask hv ((ht.pow n).pull ha) hS f' g u H (fun _ => hp' _)
      (fun _ _ => hp' _) (fun j x => by unfold u; constructor <;> omega) hf hg hu) ?_) ?_
  · intro x
    let W (i : Fin n) := (x.1 i).2 = fun _ => f (a x i)
    have eq : tpow (extended t f T) n x.1 =
        if (∀ i, W i) then tpow t n (a x) else 0 := by
      split
      next hw => exact Finset.prod_congr rfl (fun i _ => ite_eq_left (hw i))
      next hw =>
        obtain ⟨i, hi⟩ := not_forall.mp hw
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [tmul_apply, eq, shared]
    by_cases hx : tpow t n (a x) = 0
    · rw [hx]; simp
    have test (j : T) : g j x = f' x ↔ ∀ i, (x.1 i).2 j = f (a x i) :=
      (heq _ _ (fun i => ⟨_, nz x hx i, rfl⟩)).trans funext_iff
    have iff : (∀ j, g j x = f' x) ↔ ∀ i, W i := by
      simp_rw [test, W, funext_iff]
      exact forall_comm
    have uu (i j) : u i x = u j x ↔ x.2 i = x.2 j :=
      Int.ofNat_inj.trans Fin.val_inj
    simp only [iff, uu, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr and_comm rfl rfl
  · rw [Real.logb_mul (by positivity) (by positivity), bits_eq,
      Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
    unfold D at hn'
    linarith only [(div_le_iff₀ he).mp hn']

end Mask

theorem rules [TPComplete] [BlockObstruction] : Rules where
  sides_finite := Sweep.finite
  delta_eq_width := Sweep.formula
  zero _ _ := flatTest_iff.mpr fun _ _ => Cost.zero ..
  price := flatTest_price
  single h t := flatTest_iff.mpr fun _ _ => Cost.single h t
  reindex _ _ e _ := by
    have := Finite.of_equiv _ e.symm
    have := e.nonempty
    simp only [flatTest_iff, Cost.comap]
  res hr h := flatTest_iff.mpr fun _ hv => (flatTest_iff.mp h _ hv).res hr
  product h k := flatTest_iff.mpr fun _ hv => (flatTest_iff.mp h _ hv).tmul' (flatTest_iff.mp k _ hv)
  sum hS _ _ _ t c b h k := by
    simp_rw [flatTest_iff] at h
    simp only [flatTest_iff, Sweep.formula]
    refine ⟨fun _ hv => ?_, fun he => ⟨fun _ hv => ?_, Cost.weighted_bound he c k⟩⟩
    · rw [← hv.overhead]
      exact Cost.sum hS (fun i => (h i _ hv).mono (k i))
    · rw [← hv.overhead] at he ⊢
      exact Cost.weighted hS he t c (fun i => h i _ hv)
  agreement S A _ _ c := by
    rw [flatTest_iff, Sweep.formula]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Profile.exists_tight
      have e : p.ρ (sh S A) (shared S A ℂ) ≤ 2 ^ c := h p hp
      rwa [p.sh_eq_exp, hp.overhead, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at e
    · intro h _ hv
      rw [← hv.overhead] at h
      exact (Cost.share _ _).mono h
  payback _ _ _ _ _ _ _ := by
    rw [flatTest_iff, flatTest_iff, Sweep.formula]
    refine forall_congr' fun _ => forall_congr' fun hv => ?_
    rw [← hv.overhead, Cost.payback]
  move _ _ b _ _ h := flatTest_iff.mpr fun _ hv => Cost.move hv b (flatTest_iff.mp h _ hv)
  copy ht hS hr _ hh S' := flatTest_iff.mpr fun _ hv => by
    simp_rw [Sweep.formula, ← hv.overhead]
    exact Mask.copy hv.good (flatTest_iff.mp ht _ hv) hS hr hh S'
  closed L c := by
    simp only [flatTest_iff, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun hv => Cost.closed hv.good L c

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

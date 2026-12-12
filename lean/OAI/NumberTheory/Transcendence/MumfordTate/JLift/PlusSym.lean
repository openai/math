module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusSymSpec
import OAI.NumberTheory.Transcendence.Arith.Local.Fundamental
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Auxiliary symmetric quotients

For the JLift effective-threshold construction. We approximate local
polynomials; the places singled out to force inertia transpositions
and big image use tame radicals. Other prescribed finite places (as
well as the real place) can even be made totally split.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus.AuxSym

open Arith Arith.Local
open Filter Topology Function Equiv Polynomial
open scoped Classical

structure Poly (n : ℕ) where
  f : ℚ[X]
  monic : f.Monic
  degree : f.natDegree = n

variable {n : ℕ}

namespace Poly

variable (P : Poly n)

abbrev Roots : Type := P.f.rootSet qbar
def act := MulAction.toPermHom GQ P.Roots

lemma card : Nat.card P.Roots ≤ n := by
  simpa [Nat.card_coe_set_eq, P.degree] using P.f.ncard_rootSet_le qbar

lemma act_apply_val (g : GQ) (x : P.Roots) :
    (P.act g x).val = g x := rfl

lemma open_ker : IsOpen (P.act.ker : Set GQ) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have h : ∀ᶠ g in 𝓝 (1 : GQ), ∀ x : P.Roots, g x = x.val :=
    eventually_all.mpr fun x =>
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x.val) 1
  exact h.mono fun g hg => Perm.ext fun x => Subtype.ext (hg x)

variable {K : Type} [NormedField K] [CharZero K]

-- Product bound as in Mathlib.Analysis.Normed.Field.Approximation.
lemma close (φ : qbar →+* K) (x : K) (r : ℝ) (hr : 0 < r)
    (h : ‖aeval x P.f‖ < r^n) : ∃ y : P.Roots, dist x (φ y) < r := by
  let g := P.f.map (algebraMap ℚ qbar)
  have hs := (IsAlgClosed.splits g)
  have hn : g.roots.card = n := hs.natDegree_eq_card_roots.symm.trans (by simp [g, P.degree])
  rw [aeval_def, ← eval_map, (show P.f.map (algebraMap ℚ K) = g.map φ by
    unfold g; rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim ..),
    (hs.map _).eval_eq_prod_roots_of_monic ((P.monic.map _).map _),
    hs.roots_map, Multiset.map_map] at h

  by_contra! hf
  apply h.not_ge
  calc
    r ^ n = (g.roots.map (fun _ ↦ r)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, hn]
    _ ≤ (g.roots.map fun y ↦ ‖x - φ y‖).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hr.le) fun y hy =>
        dist_eq_norm x (φ y) ▸ hf ⟨y, mem_rootSet.mpr (mem_aroots.mp hy)⟩
    _ = _ := Multiset.prod_hom' g.roots (NormedField.toMulRingNorm K) _

variable {ι : Type} [Finite ι]

def Equivariant (φ : qbar →+* K) (x : ι → K) (e : ι ≃ P.Roots) : Prop :=
  ∀ (f : K → K) (g : GQ), Isometry f → (∀ y, φ (g y) = f (φ y)) →
    ∀ i j, f (x i) = x j → P.act g (e i) = e j

lemma matching (hn : Nat.card ι = n)
    (x : ι → K) (hx : Injective x)
    (F : ℕ → Poly n) (h : ∀ i, Tendsto (fun k ↦ aeval (x i) (F k).f) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ φ, ∃ e, (F k).Equivariant φ x e := by
  obtain ⟨d, hd, hsep⟩ : ∃ d > 0, ∀ i j, dist (x i) (x j) < d → i = j := by
    apply Eventually.exists (f := 𝓝[>] 0)
    refine Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    obtain rfl | hne := eq_or_ne i j
    · exact Eventually.of_forall fun _ _ => rfl
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (dist_pos.mpr (hx.ne hne)))]
        with r hr hlt
      exact (hlt.not_ge hr).elim

  have hr := half_pos hd
  filter_upwards [eventually_all.mpr fun i => (h i).norm.eventually
    (gt_mem_nhds (by simpa only [norm_zero] using pow_pos hr n))] with k hk φ
  choose y hy using fun i => (F k).close φ (x i) _ hr (hk i)
  have unique (i j : ι) (h : dist (x i) (φ (y j)) < d/2) : i = j :=
    hsep _ _ (by linarith [dist_triangle_right (x i) (x j) (φ (y j)), hy j])
  have hinj : Injective y := fun i j e => unique _ _ (e ▸ hy i)
  have hsur : Surjective y := ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hinj, le_antisymm (Nat.card_le_card_of_injective _ hinj)
      (by rw [hn]; exact (F k).card)⟩).2
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsur⟩, fun f g hf hg i j hij => ?_⟩
  obtain ⟨j', hj'⟩ := hsur ((F k).act g (y i))
  have hj := unique j j' (by
    rw [hj', act_apply_val, hg, ← hij, hf.dist_eq]; exact hy i)
  subst j'
  exact hj'.symm

end Poly

/-! ### Approximation of monic polynomials -/

abbrev Slots := Option Nat.Primes

def finitePlace (p : Nat.Primes) : PPlace ℚ p :=
  PPlace.ofHom p (algebraMap ℚ (Qpbar p))

def places : Slots → Place ℚ
  | none => .inf (.mk (algebraMap ℚ ℂ))
  | some p => (finitePlace p).place

lemma places_injective : Injective places := by
  rintro (_|p) (_|q) h
  · rfl
  · cases h
  · cases h
  · have e := Place.fin.inj h
    congr
    exact Subtype.ext ((finitePlace p).prop.symm.trans
      (by rw [e]; exact (finitePlace q).prop))

lemma approx (x : Slots → ℚ) :
    ∃ f : ℕ → ℚ, ∀ i, Tendsto (fun k ↦ (places i).abv (f k - x i)) atTop (𝓝 0) := by
  obtain ⟨y, hy, h⟩ := mem_closure_iff_seq_limit.mp
    (Place.denseRange_algebraMap_pi places_injective (fun i ↦ algebraMap ℚ _ (x i)))
  choose f hf using hy
  refine ⟨f, fun i => (tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp h i)).congr
    (fun k => ?_)⟩
  rw [← hf, dist_eq_norm, ← Place.norm_algebraMap, map_sub]
  rfl

def Near (K : Type) [NormedField K] [CharZero K] (F : ℕ → Poly n) (P : Poly n) : Prop :=
  ∀ x : K, aeval x P.f = 0 → Tendsto (fun k ↦ aeval x (F k).f) atTop (𝓝 0)

lemma approximate (P : Slots → Poly n) :
    ∃ F, Near ℂ F (P none) ∧ ∀ p : Nat.Primes, Near (Qpbar p) F (P (some p)) := by
  choose c hc using fun j => approx (fun i => (P i).f.coeff j)
  let g (k) := ∑ j ∈ Finset.range n, C (c j k) * X ^ j
  have hd (k) : (g k).degree < n :=
    (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj =>
      (degree_C_mul_X_pow_le ..).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)))
  let F k : Poly n := ⟨_, monic_X_pow_add (hd k),
    (natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hd k)).trans
      (natDegree_X_pow _)⟩
  have near (K : Type) [NormedField K] [CharZero K] (i : Slots)
      (h : ∀ y, (places i).abv y = ‖algebraMap ℚ K y‖) : Near K F (P i) := by
    intro x hx
    rw [← hx, (P i).monic.as_sum, (P i).degree]
    simp only [F, g, map_add, map_sum, map_mul, aeval_C]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => Tendsto.mul_const _
      (tendsto_iff_dist_tendsto_zero.mpr ?_))
    simpa only [h, map_sub, ← dist_eq_norm] using hc j i

  exact ⟨F, near ℂ none (fun _ => rfl), fun p =>
    near _ _ (PPlace.abv_ofHom p (algebraMap ℚ (Qpbar p)))⟩

/-! ### Split place -/

def split (n : ℕ) : Poly n where
  f := ∏ i : Fin n, (X - C (i.val : ℚ))
  monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  degree := by
    rw [natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
    simp only [natDegree_X_sub_C]
    simp

variable {F : ℕ → Poly n} {K : Type} [NormedField K] [CharZero K]

lemma split_root (i : Fin n) : aeval (i.val : K) (split n).f = 0 := by
  unfold split
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma split_place (h : Near K F (split n)) :
    ∀ᶠ k in atTop, ∀ (φ : qbar →+* K),
      Nat.card (F k).Roots = n ∧
      ∀ (f : K →+* K) (g : GQ),
        Isometry f → (∀ y, φ (g y) = f (φ y)) → (F k).act g = 1 := by
  filter_upwards [Poly.matching (by simp) (fun i : Fin n => (i.val : K))
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) F (fun i => h _ (split_root i))] with k hk φ
  obtain ⟨e, he⟩ := hk φ
  refine ⟨by rw [← Nat.card_congr e]; simp, fun f g hf hg => Perm.ext (fun x => ?_)⟩
  obtain ⟨i, rfl⟩ := e.surjective x
  exact he _ _ hf hg i i (map_natCast f _)

variable {p : Nat.Primes}

lemma arch_place (h : Near ℂ F (split n)) :
    ∀ᶠ k in atTop, Nat.card (F k).Roots = n ∧ (F k).act conjQ = 1 := by
  filter_upwards [split_place h] with k hk
  obtain ⟨h1, h2⟩ := hk qbar.val.toRingHom
  exact ⟨h1, h2 _ _ Complex.isometry_conj coe_conjQ⟩

lemma total_place (h : Near (Qpbar p) F (split n)) :
    ∀ᶠ k in atTop, ∀ (φ : qbar →+* Qpbar p) g, (F k).act (resQ φ g) = 1 := by
  filter_upwards [split_place h] with k hk φ g
  exact (hk φ).2 g.toRingHom _ (isometry_algHom g.toAlgHom) (resQ_apply φ g)

/-! ### Divisibility from a tame radical -/

lemma tame_eq_one (y : (Qpbar p)ˣ) (g : inertia p) (hy : g.val y = y) :
    tameCharacter p y g = 1 := by
  have h : tameRatio y g = 1 := Subtype.ext (by
    rw [tameRatio_coe, hy, div_self y.ne_zero]; rfl)
  exact Units.ext (by rw [tameCharacter_coe, h, map_one]; rfl)

def radical (hn : 0 < n) (p : Nat.Primes) : Poly n :=
  ⟨X ^ n - C (p.val : ℚ), monic_X_pow_sub_C _ hn.ne', natDegree_X_pow_sub_C⟩

lemma size_place {hn : 0 < n} (hp : n < p.val)
    (h : Near (Qpbar p) F (radical hn p)) :
    ∀ᶠ k in atTop, n ∣ Nat.card (F k).act.range := by
  obtain ⟨x, hx⟩ := exists_tame_radical p hn.ne'
  have hx0 : 0 < ‖x.val‖ := norm_pos_iff.mpr x.ne_zero
  filter_upwards [(h x.val (by simp [radical, hx])).norm.eventually
    (gt_mem_nhds (by simpa only [norm_zero] using pow_pos hx0 n))] with k hk
  let φ : qbar →+* Qpbar p := Classical.ofNonempty
  obtain ⟨y, hy⟩ := (F k).close φ _ _ hx0 hk
  have e : ‖x.val‖ = ‖φ y‖ := by
    rw [← norm_neg (φ y)]
    exact IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left (by
      rwa [← sub_eq_add_neg, ← dist_eq_norm]))
  let z := Units.mk0 (φ y) (norm_pos_iff.mp (e ▸ hx0))
  let d := Nat.card (F k).act.range
  refine dvd_of_fundamental_pow (Nat.not_dvd_of_pos_of_lt hn hp) (a := d) fun g => ?_
  rw [fundamental_eq hn.ne' hx, tameCharacter_eq (y := z) e, ← map_pow]
  apply tame_eq_one
  change ((g.val)^d) (φ y) = φ y
  have a : (F k).act (resQ φ g) ^ d = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (F k).act.rangeRestrict (resQ φ g)))
  rw [← resQ_apply, ← Poly.act_apply_val, map_pow, map_pow, a]
  rfl

/-! ### Forcing a single transposition -/

lemma moving (hp : 2 < p.val) :
    ∃ (x : Qpbar p) (g : inertia p),
      x ^ 2 = p.val ∧ x ≠ -x ∧ g.val x = -x := by
  have h : ¬ p.val ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
  obtain ⟨x, hx⟩ := exists_tame_radical p (by decide : 2 ≠ 0)
  have : ∃ g : inertia p, g.val x ≠ x := by
    by_contra! hfix
    apply (by decide : ¬ 2 ∣ 1)
    exact dvd_of_fundamental_pow h fun g => by
      rw [pow_one, fundamental_eq (by decide) hx]
      exact tame_eq_one x g (hfix g)
  obtain ⟨g, hg⟩ := this
  have e : g.val x = -x.val := Or.resolve_left
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← _root_.map_pow, hx, map_natCast])) hg
  exact ⟨x, g, hx, by rwa [← e, ne_comm], e⟩

def double (hn : 2 ≤ n) (p : Nat.Primes) : Poly n :=
  let r := radical (by decide : 0 < 2) p
  let s := split (n-2)
  ⟨r.f * s.f, r.monic.mul s.monic, by
    rw [natDegree_mul r.monic.ne_zero s.monic.ne_zero, r.degree, s.degree]
    omega⟩

def HasSwap (P : Poly n) (p : Nat.Primes) : Prop :=
  ∃ (φ : qbar →+* Qpbar p) (g : inertia p), (P.act (resQ φ g)).IsSwap

lemma swap_place {hn : 2 ≤ n} (hp : 2 < p.val)
    (h : Near (Qpbar p) F (double hn p)) : ∀ᶠ k in atTop, HasSwap (F k) p := by
  obtain ⟨x, g, hx, ne, hg⟩ := moving hp
  have hg' : g.val (-x) = x := by rw [map_neg, hg, neg_neg]
  let y : Bool ⊕ Fin (n-2) → Qpbar p :=
    Sum.elim (fun b => if b then x else -x) (fun i => i.val)
  have left (b) (i) : y (.inl b) ≠ y (.inr i) := by
    intro he
    have : g.val (y (.inl b)) = _ := (congrArg g.val he).trans
      ((map_natCast g.val _).trans he.symm)
    cases b
    · exact ne (hg'.symm.trans this)
    · exact ne (this.symm.trans hg)

  have hy : Injective y :=
    Sum.elim_injective.mpr
      ⟨by rintro (_|_) (_|_) <;> simp [ne, ne.symm],
       fun _ _ e => Fin.ext (Nat.cast_injective e), left⟩
  have root (i) : aeval (y i) (double hn p).f = 0 := by
    simp only [double, _root_.map_mul, mul_eq_zero]
    rcases i with (_|_) | j
    · left; simp [radical, y, hx]
    · left; simp [radical, y, hx]
    · exact .inr (split_root j)
  let φ : qbar →+* Qpbar p := Classical.ofNonempty
  filter_upwards [Poly.matching (by
    simp [Nat.card_eq_fintype_card]; omega) y hy F (fun i => h _ (root i))] with k hk
  obtain ⟨e, he⟩ := hk φ
  have he' := he _ _ (isometry_algHom g.val.toAlgHom) (resQ_apply φ g.val)
  refine ⟨φ, g, e (.inl true), e (.inl false), by simp, Perm.ext fun z => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective z
  rcases i with (_|_) | j
  · rw [swap_apply_right]; exact he' _ _ hg'
  · rw [swap_apply_left]; exact he' _ _ hg
  · rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact he' _ _ (map_natCast g.val _)

/-! ### Conclusion -/

lemma HasSwap.surj {P : Poly n} (h : HasSwap P p) (hn : n.Prime)
    (hc : Nat.card P.Roots = n) (hd : n ∣ Nat.card P.act.range) : Surjective P.act := by
  obtain ⟨φ, g, hs⟩ := h
  refine MonoidHom.range_eq_top.mp
    (Perm.subgroup_eq_top_of_swap_mem ?_ ?_ ⟨_, rfl⟩ hs)
  · rwa [← Nat.card_eq_fintype_card, hc]
  · rwa [← Nat.card_eq_fintype_card, hc, ← Nat.card_eq_fintype_card]

lemma HasSwap.swap {P : Poly n} (h : HasSwap P p) (e : P.Roots ≃ Fin n) :
    InertiaSwap (e.permCongrHom.toMonoidHom.comp P.act) p := by
  obtain ⟨φ, g, x, y, ne, hs⟩ := h
  refine ⟨φ, g, g.prop, e x, e y, e.injective.ne ne, ?_⟩
  rw [MonoidHom.comp_apply, hs]
  refine Perm.ext fun z => ?_
  obtain ⟨z, rfl⟩ := e.surjective z
  change e (Equiv.swap x y (e.symm (e z))) = _
  simp [Equiv.swap_apply_def, apply_ite e]

lemma next_prime (b : ℕ) : ∃ p : Nat.Primes, b < p.val := by
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (b+1)
  exact ⟨⟨p, h⟩, hp⟩

public theorem assemblyStep : AuxSym := by
  intro b
  obtain ⟨t, ht⟩ := next_prime b
  obtain ⟨r, hr⟩ := next_prime t.val
  obtain ⟨p, hp⟩ := next_prime r.val
  obtain ⟨q, hq⟩ := next_prime p.val
  let n := t.val
  have hn : 2 ≤ n := t.prop.two_le
  obtain ⟨F, h0, h⟩ := approximate (fun
    | none => split n
    | some s =>
      if s.val ≤ b then split n else
      if r.val < s.val then double hn s else radical (by omega) s)
  have swaps (s : Nat.Primes) (hs : r.val < s.val) : ∀ᶠ k in atTop, HasSwap (F k) s :=
    swap_place (hn := hn) (by omega) (by
      simpa only [ite_eq_right (show ¬s.val ≤ b by omega), ite_eq_left hs] using h s)
  have small : ∀ᶠ k in atTop, ∀ s : Nat.Primes, s.val ≤ b →
      ∀ (φ : qbar →+* Qpbar s) g, (F k).act (resQ φ g) = 1 := by
    have hf : {s : Nat.Primes | s.val ≤ b}.Finite :=
      Set.Finite.of_finite_image
        ((Set.finite_Iic b).subset (by rintro _ ⟨s, hs, rfl⟩; exact hs))
        Subtype.val_injective.injOn
    exact (eventually_all_finite hf).mpr fun s (hs : s.val ≤ b) =>
      total_place (by simpa only [ite_eq_left hs] using h s)

  have hrad : Near (Qpbar r) F (radical (by omega) r) := by
    simpa only [ite_eq_right (show ¬r.val ≤ b by omega), ite_eq_right (lt_irrefl r.val)] using h r
  obtain ⟨k, ⟨hc, hconj⟩, hs, hd, h1, h2⟩ := ((arch_place h0).and (small.and
    ((size_place hr hrad).and ((swaps p hp).and (swaps q (hp.trans hq)))))).exists
  let e := Finite.equivFinOfCardEq hc
  refine ⟨n, ht.le, e.permCongrHom.toMonoidHom.comp (F k).act, ?_, ?_, ?_, ?_,
    p, q, by omega, by omega, ne_of_apply_ne _ hq.ne, h1.swap e, h2.swap e⟩
  · exact e.permCongrHom.surjective.comp (h1.surj t.prop hc hd)
  · rw [MonoidHom.ker_comp_of_injective _ _ e.permCongrHom.injective]
    exact (F k).open_ker
  · rw [MonoidHom.comp_apply, hconj, map_one]
  · intro s h φ g _
    rw [MonoidHom.comp_apply, hs s h, map_one]

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus.AuxSym

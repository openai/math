module

public import OAI.NumberTheory.Transcendence.Modularity.Lower.Family
import OAI.NumberTheory.Transcendence.Modularity.Volume.Diamond
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Bounded generators for the Whittaker module

Part of the proof of `Modularity.Lower`. Consider as tuples over the tester ring
the products of Kirillov functions (Whittaker functions on `diag(y,1)`) at varying `y`
over the bad primes. We need a bound, independent of weights and auxiliary primes,
on the number of generators of their span.

We first give bounds for the span at each prime.
Valuation of `y`: bounded below on the support by unipotent invariance,
while high values reduce by the Whittaker-Jacquet recurrence.
Unit part of `y`: fixed finite quotient at each base prime by uniform open invariance.
At auxiliary primes a uniform bound comes from the quadratic relation of diamond
characters over the tester (and cyclicity of residue units).

Then, by Cayley-Hamilton, to force a uniform nilpotence exponent it suffices
to show that the gap takes this module into the maximal-ideal-of-scalars times
itself. This gives the reduction `of_action`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Lower
open Nat (Primes)
open Arith Arith.Local Filter

variable {p : Primes} {q : Primes} {b : Base p} {I : Type} {F : Family b I}

namespace Vectors

variable (V : Vectors F)

def W (q) (g : GLq q) (i) := (F.e i).L q (((F.e i).loc q).ρ g (V.u i q))

def Y (q) (y) := V.W q (GLq.a q y)

def U (q) := Submodule.span F.T (Set.range (V.Y q))

abbrev Args := (q : Primes) → ℚ_[q]ˣ

def product (y : Args) := ∏ q ∈ F.bad, V.Y q (y q)

/-- The Whittaker module. It is important to generate just by products, not
divide by a primitive coefficient or saturate. -/
def M := Submodule.span F.T (Set.range V.product)
lemma product_mem (y) : V.product y ∈ V.M :=
  Submodule.subset_span ⟨_,rfl⟩

lemma detects [Packets] [GLq.Whittaker] (i) : ∃ x ∈ V.M, x i ≠ 0 := by
  have h q (hq : q ∈ F.bad) : ∃ y, V.Y q y i ≠ 0 :=
    (F.e i).L_kirillov q _ ((V.loc i q).nz (ne_of_mem_of_not_mem hq F.p_not_bad))
  choose! y hy using h
  refine ⟨_, V.product_mem y, ?_⟩
  rw [product,Finset.prod_apply]; exact Finset.prod_ne_zero_iff.mpr hy

lemma M_eq : V.M = ∏ q ∈ F.bad, V.U q := by
  simp only [M,U,Submodule.prod_span]
  congr 1
  ext x
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨fun q => V.Y q (y q), fun _ => ⟨_,rfl⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose! y hy using @hg
    exact ⟨@y,Finset.prod_congr rfl fun q h => hy h⟩

open GLq (πq ordq uq rf)

lemma Y_vanish [Packets] [GLq.Whittaker] {m : ℕ}
    (h : ∀ i, ((F.e i).loc q).ρ (GLq.n q (πq q ^ m).val) (V.u i q) = V.u i q)
    {y} (hy : ordq q y < -(m : ℤ)) :
    V.Y q y = 0 := by
  funext i
  change V.W q (GLq.a q y) i = 0
  by_contra hn
  let z := y * πq q ^ m
  have e : GLq.ψ q z.val = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul,W,← (F.e i).L_whitt q,← Module.End.mul_apply,← map_mul]
    rw [show GLq.n q z.val * GLq.a q y = _ from (G2.a_n y (πq q ^ m).val).symm]
    rw [map_mul,Module.End.mul_apply]
    exact congrArg _ (congrArg _ (h i))
  have ho : (0 : ℤ) ≤ ordq q z :=
    (GLq.le_ordq ..).mpr (by simpa using (GLq.ψ_one ..).mp e)
  simp [z] at ho
  omega

lemma recData [Weighted] (hne : q ≠ p) (i) :
    GLq.RecData ((F.e i).loc q) (F.tr (FrobQ q) i) (F.det (FrobQ q) i) := by
  have ha : IsArt q (πq q) (Frob q) := by
    rw [show πq q = primeElt q from Units.ext (by simp)]
    exact isArt_art _
  intro α β h
  have ht := ((F.att i).compat b.good hne).trace h ha
  have hd := ((F.att i).compat b.good hne).det_param h ha
  rw [GR.tr_map] at ht
  rw [GR.det_map] at hd
  exact ⟨ht,hd⟩

def Recurrent (q : Primes) (D : ℕ) : Prop :=
  ∀ y, (D : ℤ) ≤ ordq q y → ∀ i, GLq.Recurs (F.tr (FrobQ q) i)
    (F.det (FrobQ q) i) (fun y => V.Y q y i) y

variable {V}

lemma Recurrent.step {D} (hr : V.Recurrent q D) (hne : q ≠ p)
    {M : Submodule F.T (I → ℂ)} {y} (hy : (D : ℤ) ≤ ordq q y)
    (h₀ : V.Y q y ∈ M) (h₁ : V.Y q (πq q * y) ∈ M) :
    V.Y q (πq q ^ 2 * y) ∈ M := by
  convert M.smul_mem ⟨_, F.T.pow_mem (F.qinv_mem hne) 2⟩
    (M.sub_mem (M.smul_mem ⟨_, F.T.mul_mem (F.tr_mem (FrobQ q))
      (F.const_mem (.natCast p q))⟩ h₁) (M.smul_mem ⟨_, F.det_mem (FrobQ q)⟩ h₀)) using 1
  funext i
  change _ = (q.val : ℂ)⁻¹ ^ 2 * (F.tr (FrobQ q) i * q.val * V.Y q (πq q * y) i -
    F.det (FrobQ q) i * V.Y q y i)
  have e := hr y hy i
  unfold GLq.Recurs at e
  rw [← e, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q.prop.ne_zero))]

variable (V)

lemma U_gen [Packets] [GLq.Whittaker] (hne : q ≠ p) (m D : ℕ) (u : Finset ℤ_[q]ˣ)
    (hn : ∀ i, ((F.e i).loc q).ρ (GLq.n q (πq q ^ m).val) (V.u i q) = V.u i q)
    (hr : V.Recurrent q D)
    (hu : ∀ (N : Submodule F.T (I → ℂ)) y,
      (∀ x ∈ u, V.Y q (y * uq q x) ∈ N) → ∀ x, V.Y q (y * uq q x) ∈ N) :
    ∃ s : Finset (I → ℂ), s.card ≤ (m + D + 2) * u.card ∧ Submodule.span F.T ↑s = V.U q := by
  classical
  let r := Finset.Icc (-(m : ℤ)) (D + 1)
  let s := (r ×ˢ u).image fun z => V.Y q (πq q ^ z.1 * uq q z.2)
  let N := Submodule.span F.T (s : Set (I → ℂ))
  have hc : r.card = m + D + 2 := by rw [Int.card_Icc]; omega
  refine ⟨s, Finset.card_image_le.trans (by rw [Finset.card_product,hc]),
    le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)⟩
  · intro z hz
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hz
    exact Set.mem_range_self _
  rintro _ ⟨y,rfl⟩
  change V.Y q y ∈ N
  induction h : (ordq q y).toNat using Nat.strong_induction_on generalizing y with
  | h k ih =>
    rcases lt_or_ge (ordq q y) (-(m : ℤ)) with hl|hl
    · rw [V.Y_vanish hn hl]; exact N.zero_mem
    rcases le_or_gt (ordq q y) (D + 1 : ℤ) with hm|hm
    · rw [← GLq.uq_up_mul q y,mul_comm]
      refine hu N _ ?_ _
      intro x hx
      apply Submodule.subset_span
      apply Finset.mem_image.mpr
      refine ⟨(ordq q y,x), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hm⟩,hx⟩
    rw [← mul_inv_cancel_left (πq q ^ 2) y]
    refine hr.step hne ?_ (ih _ ?_ _ rfl) (ih _ ?_ _ rfl) <;>
      simp only [GLq.ordq_mul, GLq.ordq_inv, GLq.ordq_pow, GLq.ordq_πq] <;> omega

lemma Y_shift {i : I} {z : ℚ_[q]ˣ} {c : ℂ}
    (h : ((F.e i).loc q).ρ (GLq.a q z) (V.u i q) = c • V.u i q) (y) :
    V.Y q (y * z) i = c * V.Y q y i := by
  rw [Y,W,map_mul,map_mul,Module.End.mul_apply,h,map_smul,map_smul]
  rfl

lemma unit_cover (q : Primes) (m : ℕ) :
    ∃ u : Finset ℤ_[q]ˣ, ∀ x, ∃ z ∈ u, GLq.a q ((uq q z)⁻¹ * uq q x) ∈ GLq.Kp q m := by
  obtain ⟨u, -, hu⟩ := isCompact_univ.elim_nhds_subcover (fun z : ℤ_[q]ˣ =>
    (fun x => GLq.a q ((uq q z)⁻¹ * uq q x)) ⁻¹' GLq.Kp q m) (by
      intro z _
      apply IsOpen.mem_nhds
      · exact (GLq.isOpen_Kp q m).preimage
          ((G2.continuous_a _).comp (continuous_const.mul (GLq.continuous_uq q)))
      · simp)
  exact ⟨u,fun x => by simpa using hu (Set.mem_univ x)⟩

lemma U_base [Packets] [Weighted] [GLq.Whittaker] (b : Base p) (q : Primes) :
    ∃ n, ∀ (I : Type) (F : Family b I) (V : Vectors F), q ≠ p → q ∉ F.Q →
      ∃ s : Finset (I → ℂ), s.card ≤ n ∧ Submodule.span F.T ↑s = V.U q := by
  obtain ⟨t,ht⟩ := b.basic q
  obtain ⟨m, -, hm⟩ := (GLq.Kp_basis q).mem_iff.mp (t.ker_open.mem_nhds t.ker.one_mem)
  obtain ⟨u,hu⟩ := unit_cover q m
  obtain ⟨D,hD⟩ := GLq.Whittaker.recurs q m
  refine ⟨(m+D+2)*u.card, fun I F V hne hout => ?_⟩
  have hf i : V.u i q ∈ ((F.e i).loc q).Fixed (GLq.Kp q m) := by
    have h := (V.loc i q).pass hne
    rw [F.panel_base i hout,ht] at h
    exact ((F.e i).loc q).Fixed_anti hm h.fixed
  refine V.U_gen hne m D u ?_ ?_ ?_
  · intro i
    refine ((F.e i).loc q).mem_Fixed.mp (hf i) _ ((GLq.n_mem_Kp ..).mpr ?_)
    rw [Units.val_pow_eq_pow_val, norm_pow, GLq.val_πq, GLq.norm_q]
  · intro y hy i
    exact hD _ ((F.e i).generic q) _ _ (recData hne i) _ ((F.e i).L_whitt q) _ (hf i) y hy
  · intro N y h x
    obtain ⟨z,hz,hk⟩ := hu x
    convert h z hz using 1
    funext i
    have he := ((F.e i).loc q).mem_Fixed.mp (hf i) _ hk
    simpa [mul_assoc] using V.Y_shift (he.trans (one_smul ℂ _).symm) (y * uq q z)

/-! ### Auxiliary primes -/

lemma tw_ne (hq : q ∈ F.Q) : q ≠ p :=
  ne_of_mem_of_not_mem hq (F.out_of_mem b.p_mem)

lemma tw_active (hq : q ∈ F.Q) (i) (g : GLq.I q) :
    ((F.e i).loc q).ρ g (V.u i q) =
      GLq.dia q (F.tw i q hq).η (F.tw i q hq).θ g • V.u i q := by
  have h := (V.loc i q).pass (tw_ne hq)
  rw [F.panel_tw i hq,TW.probe] at h
  exact h.dia _

lemma tw_unip (hq : q ∈ F.Q) (i) :
    ((F.e i).loc q).ρ (GLq.n q 1) (V.u i q) = V.u i q := by
  let g : GLq.I q := ⟨GLq.n q 1, (GLq.n_mem_K0 ..).mpr (by simp)⟩
  have e : GLq.iRed q g = GLq.iRed q 1 :=
    (GLq.iRed_eq ..).mpr (by simp [g,(GLq.r_pos q).le])
  exact (V.tw_active hq i g).trans (by simp [GLq.dia_apply,e])

lemma tw_shift (hq : q ∈ F.Q) (i y x) :
    V.Y q (y * uq q x) i = (F.tw i q hq).η (rf q x) * V.Y q y i := by
  let g : GLq.I q := ⟨GLq.a q (uq q x), (GLq.a_mem_K0 ..).mpr (GLq.norm_uq ..)⟩
  have h0 := (GLq.iRed_fst_eq q g x).mpr (by simp [g,(GLq.r_pos q).le])
  have h1 := (GLq.iRed_snd_eq q g 1).mpr (by simp [g,(GLq.r_pos q).le])
  apply V.Y_shift
  exact (V.tw_active hq i g).trans (by simp [GLq.dia_apply,h0,h1])

variable [Packets] [Weighted] [GLq.Theory]

lemma tw_power (hq : q ∈ F.Q) {N : Submodule F.T (I → ℂ)}
    {y : ℚ_[q]ˣ} {x : ℤ_[q]ˣ}
    (hy : V.Y q y ∈ N) (hx : V.Y q (y * uq q x) ∈ N) (n : ℕ) :
    V.Y q (y * uq q (x ^ n)) ∈ N := by
  induction n using Nat.twoStepInduction with
  | zero => simpa
  | one => simpa
  | more n h0 h1 =>
    let g := Modularity.loc q (art q (uq q x))
    convert N.sub_mem (N.smul_mem ⟨_, F.tr_mem g⟩ h1)
      (N.smul_mem ⟨_, F.det_mem g⟩ h0) using 1
    funext i
    obtain ⟨ht,hd⟩ := (F.att i).dia b.good (tw_ne hq) (F.aux i q hq) x (isArt_art _)
    change F.tr g i = _ at ht
    change F.det g i = _ at hd
    change _ = F.tr g i * V.Y q (y * uq q (x ^ (n+1))) i -
      F.det g i * V.Y q (y * uq q (x ^ n)) i
    rw [V.tw_shift hq,V.tw_shift hq,V.tw_shift hq,ht,hd]
    simp only [map_pow]
    ring

lemma U_tw [GLq.Whittaker] (hq : q ∈ F.Q) :
    ∃ s : Finset (I → ℂ), s.card ≤ 4 ∧ Submodule.span F.T ↑s = V.U q := by
  classical
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q)ˣ)
  obtain ⟨x,rfl⟩ := GLq.surjective_rf q a
  obtain ⟨s,hc,hs⟩ := V.U_gen (tw_ne hq) 0 0 {1,x}
    (by simpa using V.tw_unip hq)
    (by
      intro y hy i
      exact GLq.Whittaker.recurs_dia ((F.e i).generic q) (recData (tw_ne hq) i)
        ((F.e i).L_whitt q) _ _ (V.tw_active hq i) y (by simpa using hy))
    (by
      intro N y h z
      obtain ⟨n,hn⟩ := ha (rf q z)
      change rf q x ^ n = rf q z at hn
      convert V.tw_power hq (by simpa using h 1 (by simp)) (h x (by simp)) n using 1
      funext i
      rw [V.tw_shift hq,V.tw_shift hq,map_pow,hn])
  exact ⟨s, hc.trans (Nat.mul_le_mul_left 2 (Finset.card_le_two)), hs⟩

end Vectors

/-! ### The product -/

open scoped Pointwise in
lemma bounded_prod {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (U : Primes → Submodule R A) (s : Finset Primes) (n : Primes → ℕ)
    (h : ∀ q ∈ s, ∃ t : Finset A, t.card ≤ n q ∧ Submodule.span R ↑t = U q) :
    ∃ t : Finset A, t.card ≤ ∏ q ∈ s, n q ∧ Submodule.span R ↑t = ∏ q ∈ s, U q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by simp [Submodule.one_eq_span]⟩
  | @insert q s hq ih =>
    obtain ⟨u,hu,eu⟩ := h q (Finset.mem_insert_self ..)
    obtain ⟨v,hv,ev⟩ := ih fun _ hx => h _ (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    exact ⟨u * v, Finset.card_mul_le.trans (Nat.mul_le_mul hu hv),
      by rw [Finset.coe_mul, ← Submodule.span_mul_span,eu,ev]⟩

theorem Base.bounded [Packets] [GLq.Whittaker] [Weighted] [GLq.Theory]
    (b : Base p) (m : ℕ) :
    ∃ n, ∀ (I : Type) (F : Family b I) (V : Vectors F), F.Q.card = m →
      ∃ s : Finset (I → ℂ), s.card ≤ n ∧ Submodule.span F.T ↑s = V.M := by
  choose n hn using Vectors.U_base b
  refine ⟨(∏ q ∈ b.S.erase p, n q) * 4^m, fun I F V hm => ?_⟩
  let N q := if q ∈ F.Q then 4 else n q
  have he : (∏ q ∈ b.S.erase p, n q) * 4^m = ∏ q ∈ F.bad, N q := by
    rw [Family.bad, Finset.prod_union
      (F.disjoint.symm.mono_left (Finset.erase_subset ..))]
    congr 1
    · exact Finset.prod_congr rfl fun q h =>
        (ite_eq_right (F.out_of_mem (Finset.mem_of_mem_erase h))).symm
    · rw [← hm, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun q h => (ite_eq_left h).symm
  rw [V.M_eq, he]
  refine bounded_prod _ _ _ fun q h => ?_
  dsimp only [N]
  split_ifs with hq
  · exact V.U_tw hq
  · exact hn q I F V (ne_of_mem_of_not_mem h F.p_not_bad) hq

/-! ### Passing from the Whittaker module back to the tester -/

open Polynomial in
lemma determinant_step {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (M : Submodule R A)
    (hf : ∀ c : R, (∀ y ∈ M, c • y = 0) → c = 0)
    {s : Finset A} {n} (hc : s.card ≤ n) (hM : Submodule.span R ↑s = M)
    (J : Ideal R) (x : R) (hx : ∀ y ∈ M, x • y ∈ J • M) :
    x ^ n ∈ J := by
  have : Module.Finite R M := Module.Finite.iff_fg.mpr ⟨s,hM⟩
  obtain ⟨P,hm,hd,hj,he⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      R (algebraMap R (Module.End R M) x) J (by
        rintro _ ⟨y,rfl⟩
        rw [← Submodule.comap_map_eq_of_injective M.subtype_injective (J • ⊤),
          Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
        exact hx y y.property)
  have hle : P.natDegree ≤ n := by
    rw [hd,M.spanFinrank_top, ← hM]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans (by simpa)
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at he
  have e : P.eval x = 0 := hf _ fun y hy =>
    congrArg Subtype.val (DFunLike.congr_fun he ⟨y,hy⟩)
  rw [eval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_mul,add_comm,
    add_eq_zero_iff_eq_neg] at e
  apply J.mem_of_dvd (pow_dvd_pow x hle)
  rw [e]
  exact J.neg_mem (sum_mem fun i hi => J.mul_mem_right _
    (Ideal.pow_le_self (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne' (hj i)))

open IsLocalRing

namespace Family

variable (F)

def embT : tester (OBar p) F.r →+* F.T := F.embed.rangeRestrict

def J : Ideal F.T :=
  ((maximalIdeal (OBar p)).map (algebraMap _ (tester (OBar p) F.r))).map F.embT

theorem mem_J_iff (x) :
    F.embT x ∈ F.J ↔
      x ∈ (maximalIdeal (OBar p)).map (algebraMap _ (tester (OBar p) F.r)) := by
  refine ⟨fun hx => ?_, Ideal.mem_map_of_mem _⟩
  obtain ⟨w,hw,ew⟩ := (Ideal.mem_map_iff_of_surjective _
    (show Function.Surjective F.embT from F.embed.rangeRestrict_surjective)).mp hx
  exact F.embed_injective (congrArg Subtype.val ew) ▸ hw

lemma small_mul_mem (N : Submodule F.T (I → ℂ)) {x} (hx : pnorm p x < 1) {y} (hy : y ∈ N) :
    (fun i => x * y i) ∈ F.J • N := by
  obtain ⟨a,rfl⟩ := Integral.exists_oToC hx.le
  have ha : a ∈ maximalIdeal (OBar p) := (residue_eq_zero_iff _).mp (by
    rw [← (residue _).map_zero, ← close_oToC,Close,map_zero,sub_zero]; exact hx)
  exact Submodule.smul_mem_smul ((F.mem_J_iff _).mpr (Ideal.mem_map_of_mem _ ha)) hy

end Family

theorem Vectors.conclude [Packets] [GLq.Whittaker] (V : Vectors F) {n : ℕ}
    (hb : ∃ s : Finset (I → ℂ), s.card ≤ n ∧ Submodule.span F.T ↑s = V.M)
    (ha : ∀ y, F.X * V.product y ∈ F.J • V.M) :
    tester.gap (OBar p) F.r b.s ^ n ∈
      (maximalIdeal (OBar p)).map (algebraMap _ (tester (OBar p) F.r)) := by
  obtain ⟨s,hc,hM⟩ := hb
  rw [← F.mem_J_iff,map_pow]
  refine determinant_step V.M ?_ hc hM _ _ ?_
  · intro c h
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨y,hy,hn⟩ := V.detects i
    have : c.val i * y i = 0 := congrFun (h y hy) i
    exact (mul_eq_zero.mp this).resolve_right hn
  · intro z hz
    induction hz using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨y,rfl⟩ := hw
      exact ha y
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [smul_add]; exact add_mem h k
    | smul a _ _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h

/-- It remains to prove the gap-action congruence on bad Whittaker products. -/
theorem of_action [Packets] [Bridge] [ProductTheory] [GLq.Whittaker] [Weighted] [GLq.Theory]
    (bm : Volume.BM)
    (ha : ∀ {p : Primes} {b : Base p} {I : Type} [Finite I] {F : Family b I}
      (V : Vectors F) y, F.X * V.product y ∈ F.J • V.M) :
    Lower := by
  intro p hp ρ S P B setup basic s hm hne hw hs χ hχ hd
  by_contra hf
  let b : Base p :=
    ⟨hp,ρ,setup.good,S,setup.p_mem,P,setup.panel.tame,basic,setup.support,
      s,hm,hne,hs,χ,hχ,hd,hf⟩
  obtain ⟨m,H⟩ := bm hp setup s hm hne hw
  obtain ⟨n,hb⟩ := b.bounded m
  obtain ⟨Q,I,_,e,r,hQ,hc,-,hg,-,he,hr,hbase,haux,hgap⟩ := H n
  choose tw aux using (show ∀ i, ∀ q ∈ Q, ∃ t : TW p q, t.probe.Hits p (e i) from by
    intro i q hq
    obtain ⟨α,β,d,hα,hβ,hh⟩ := haux i q hq
    exact ⟨⟨α,β,d,hα,hβ⟩,hh⟩)
  let F : Family b I := ⟨Q,hQ,hg,e,r,he,hr,hbase,tw,aux⟩
  obtain ⟨V⟩ := F.vectors
  exact hgap (V.conclude (hb I F V hc) (ha V))

end OAI.NumberTheory.Transcendence.Modularity.Lower

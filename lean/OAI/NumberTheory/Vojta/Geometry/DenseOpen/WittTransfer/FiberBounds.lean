module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ImplicitEquations
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.CoefficientSpaces
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.UniformConcentration
public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Fintype.Order

/-!
Path count applied at all positive-characteristic fibers. There is no
additional good-reduction requirement left here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open MvPolynomial Jacobian Jacobian.Count OAI.NumberTheory.ABC.Witt

variable {σ I : Type}

private abbrev Mixed (σ I : Type) (m : ℕ) :=
  σ ⊕ I × Fin (m+1)

private def baseW {m : ℕ} : Mixed σ I m → ℝ := Sum.elim 1 0

private def slotW {m : ℕ} (p : ℕ) : Mixed σ I m → ℝ := Sum.elim 0 (wt p)

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

section lift

variable [Finite σ] [Fintype I]
variable {δ D : ℝ} {p m : ℕ}


private lemma row_bound (e : Exps I m) (hD : 0 ≤ D) (hδ : δ ≤ 1)
    (h : ∀ i, |rowWt p i e - D| ≤ δ * D) :
    Finsupp.weight (fun j => (p : ℝ) ^ (j.2.val + 1)) e ≤ 2 * Fintype.card I * D := by
  have eq : ∑ i, rowWt p i e = Finsupp.weight (fun j => (p : ℝ) ^ (j.2.val + 1)) e := by
    classical
    simp only [rowWt, Finsupp.weight_apply, Finsupp.sum]
    rw [Finset.sum_comm]
    simp [smul_ite]
  rw [← eq, mul_comm 2, mul_assoc]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2*D) fun i _ => ?_) ?_
  · linarith [(abs_le.mp (h i)).2, mul_le_mul_of_nonneg_right hδ hD]
  · simp


private lemma deg_zero_weight {τ : Type} (f : MvPolynomial τ K) : Deg 0 0 f :=
  fun _ _ => by simp [Finsupp.weight_apply]

/-- Lift small coefficients to base polynomials. -/
private lemma mixed (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (x : σ → R) {f : PosPoly I m R}
    (hf : Typical K (frange x) p D δ f) :
    ∃ Q : MvPolynomial (Mixed σ I m) K,
      Deg baseW (δ*D) Q ∧ Deg (slotW p) (2 * Fintype.card I * D) Q ∧
      ∀ {A : Type} [CommRing A] [Algebra K A] (H : R →ₐ[K] A) (z : Mixed σ I m → A),
        z ∘ Sum.inl = H ∘ x →
        aeval z Q = eval₂Hom H.toRingHom (fun (i, n) => z (Sum.inr (i, n.succ))) f := by
  choose P hd he using fun e => (cost_frange x (mul_nonneg hδ hD) _).mp (hf.coeff_mem e)
  let sl : I × Fin m → Mixed σ I m := fun (i, n) => Sum.inr (i, n.succ)
  refine ⟨∑ e ∈ f.support, rename Sum.inl (P e) * rename sl (monomial e 1),
    Deg.sum (fun e _ => ?_), Deg.sum (fun e he => ?_), ?_⟩
  · have deg := (Deg.total (P e)).mono ((Nat.cast_le.mpr (hd e)).trans
      (Nat.floor_le (mul_nonneg hδ hD)))
    refine Deg.mono (Deg.mul (deg.rename (fun _ => le_rfl)) ((deg_zero_weight _).rename (fun _ => le_rfl))) ?_
    simp
  · have bound := row_bound e hD hδ' (hf.wt e he)
    refine Deg.mono (Deg.mul ((deg_zero_weight _).rename (fun _ => le_rfl))
      ((Deg.monomial bound).rename (fun _ => le_rfl))) ?_
    simp
  · intro A _ _ H z hz
    rw [map_sum]
    conv => rhs; rw [as_sum f, map_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [map_mul, aeval_rename, aeval_rename, hz, aeval_monomial,
      map_one, one_mul, eval₂Hom_monomial, ← he]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun (comp_aeval x H) _).symm rfl

private lemma pilot (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (x : I → R) {f : PosPoly I m R} (hne : f ≠ 0)
    (hf : Typical K (frange x) p D δ f) :
    ∃ P : WP I (m+1) K, P ≠ 0 ∧ Deg (wt p) ((2*Fintype.card I + 1)*D) P ∧
      ∀ {A : Type} [CommRing A] [Algebra K A] (H : R →ₐ[K] A) (z : I × Fin (m+1) → A),
        (∀ i, z (i, 0) = H (x i)) →
        aeval z P = eval₂Hom H.toRingHom (fun (i, n) => z (i, n.succ)) f := by
  obtain ⟨Q, hb, hs, he⟩ := mixed hD hδ hδ' x hf
  let ix : Mixed I I m → I × Fin (m+1) := Sum.elim (fun i => (i, 0)) id
  refine ⟨rename ix Q, ?_, ?_, ?_⟩
  · intro h
    let H := IsScalarTower.toAlgHom K R (PosPoly I m R)
    let z : I × Fin (m+1) → PosPoly I m R :=
      fun (i, n) => Fin.cases (C (x i)) (fun j => X (i, j)) n
    have eq := he H (z ∘ ix) (funext fun _ => rfl)
    rw [← aeval_rename, h, map_zero] at eq
    change 0 = aeval X f at eq
    exact hne (by simpa using eq.symm)
  · refine ((hb.add_weight hs).rename ?_).mono ?_
    · rintro (i|j) <;> simp [baseW, slotW, ix, wt]
    · rw [add_mul, add_comm]
      gcongr
  · intro A _ _ H z hz
    rw [aeval_rename, he H (z ∘ ix) (funext hz)]
    rfl

end lift


variable {Λ T A : Type} [CommRing Λ] [CommRing T] [Fintype I]
variable {p m : ℕ} [Fact p.Prime]

/-- The desired certificate conditions in one fiber (without projection). -/
structure Fiber
    (c : Λ →+* T) (gen : σ → T) (t : I → T) (y g : A → I → T) (j : A → T)
    (k : Λ →+* W p (m+1) K) (B D : ℕ)
    (P : WP I (m+1) K) (Q : A → MvPolynomial (σ ⊕ I × Fin (m+1)) K) : Prop where
  ne : P ≠ 0
  degree : Deg (wt p) (↑((2 * Fintype.card I + 1) * D)) P
  cost : ∀ a d, d ∈ (Q a).support →
    B * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ D ∧
    Finsupp.weight (Sum.elim (fun _ => 0) (fun r => p ^ r.2.val)) d ≤ (2*Fintype.card I+1)*D
  identity {S : Type} [CommRing S] [Algebra K S] (r : T →+* W p (m+1) S)
      (hr : ∀ x, W.map (algebraMap K S) (k x) = r (c x)) (a : A) :
    W.base (r (j a)) ^ D * waeval (r ∘ t) P =
      aeval (Sum.elim (W.base ∘ r ∘ gen) (fun (i, n) =>
        (W.teich (W.base (r (g a i))) * r (y a i)).slot n)) (Q a)


open scoped TensorProduct in
private lemma universal (c : Λ →+* T) (k : Λ →+* W p (m+1) K) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (φ : T →+* R),
      ((algebraMap K R).comp W.base).comp k = φ.comp c ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] (r : T →+* W p (m+1) S),
        (∀ x, W.map (algebraMap K S) (k x) = r (c x)) →
        ∃ H : R →ₐ[K] S, ∀ x, H (φ x) = W.base (r x) := by
  let := c.toAlgebra
  let := (W.base.comp k).toAlgebra
  let f : T →ₐ[Λ] K ⊗[Λ] T := Algebra.TensorProduct.includeRight
  refine ⟨_, inferInstance, inferInstance, f.toRingHom, RingHom.ext fun x => ?_, ?_⟩
  · exact (IsScalarTower.algebraMap_apply Λ K _ x).symm.trans (f.commutes x).symm
  · intro S _ _ r hr
    let := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
    have : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq' rfl
    have hc (x : Λ) : W.base (r (c x)) = algebraMap Λ S x := by
      rw [← hr, W.base_apply, W.slot_map]
      rfl
    let g : T →ₐ[Λ] S := { W.base.comp r with commutes' := hc }
    refine ⟨Algebra.TensorProduct.lift (Algebra.ofId K S) g (fun _ _ => Commute.all ..), ?_⟩
    intro x
    change _ = g x
    simp [f]


omit [Fact p.Prime] in
private lemma cost {Q : MvPolynomial (Mixed σ I m) K} {B D : ℕ} {δ : ℝ}
    (hδ : B * δ ≤ 1) (hb : Deg baseW (δ * D) Q)
    (hs : Deg (slotW p) (2 * Fintype.card I * D) Q)
    (d) (hd : d ∈ Q.support) :
    B * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ D ∧
    Finsupp.weight (Sum.elim (fun _ => 0) (fun r => p ^ r.2.val)) d ≤ (2*Fintype.card I+1)*D := by
  have cast (v : Mixed σ I m → ℕ) (w : Mixed σ I m → ℝ) (h : ∀ i, (v i : ℝ) = w i) :
      (Finsupp.weight v d : ℝ) = Finsupp.weight w d := by
    simp [Finsupp.weight_apply, Finsupp.sum, h]
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, cast _ baseW (by rintro (_|_) <;> simp [baseW])]
    refine (mul_le_mul_of_nonneg_left (hb d hd) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ
  · refine le_trans ?_ (Nat.mul_le_mul_right D (Nat.le_succ _))
    apply (Nat.cast_le (α := ℝ)).mp
    rw [cast _ (slotW p) (by rintro (_|_) <;> simp [slotW, wt])]
    push_cast
    exact hs d hd


variable [Fintype σ] [DecidableEq I] [Fintype A]

open Filter in
lemma uniform (count : LongJets') (imp : ImplicitWittTransition)
    (c : Λ →+* T) (gen : σ → T) (t : I → σ) (y g : A → I → T) (j : A → T)
    (tab : Table c (Set.range gen) (gen ∘ t))
    (w : ∀ a, Wire c (Set.range gen) (gen ∘ t) (y a) (g a) (j a))
    (B : ℕ) :
    ∃ m, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
        (k : Λ →+* W p (m+1) K),
        ∃ P Q, Fiber c gen (gen ∘ t) y g j k B (n*p^m) P Q := by
  obtain ⟨δ, hδ, hδ', hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ B * δ ≤ 1 :=
    ⟨(B+1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp),
      by rw [← div_eq_mul_inv, div_le_one (by positivity)]; simp⟩
  obtain ⟨b, hb, hdeg⟩ : ∃ b : ℝ, 1 ≤ b ∧ ∀ a i, (((w a).P i).totalDegree : ℝ) ≤ b := by
    obtain ⟨b, hb⟩ := Finite.exists_le (fun (a, i) => (((w a).P i).totalDegree : ℝ))
    exact ⟨max 1 b, le_max_left .., fun a i => (hb (a, i)).trans (le_max_right ..)⟩

  obtain ⟨L, hLσ, hLA, hLt, hLC, hlen⟩ :
      ∃ L, Fintype.card σ ≤ L ∧ Fintype.card A ≤ L ∧
        Fintype.card tab.J ≤ L+1 ∧ tab.C ≤ L+1 ∧
        ∀ a, (w a).ls.length + 1 ≤ L := by
    obtain ⟨l, h⟩ := Finite.exists_le (fun a => (w a).ls.length + 1)
    exact ⟨Fintype.card σ + Fintype.card A + Fintype.card tab.J + tab.C + l,
      by omega, by omega, by omega, by omega, fun a => (h a).trans (Nat.le_add_left ..)⟩
  have hb' := zero_le_one.trans hb
  obtain ⟨m₀, hm₀⟩ := count I L (moveCost b) (by unfold moveCost; positivity) δ hδ
  obtain ⟨m, hmpos, hm⟩ : ∃ m, 0 < m ∧ m₀ ≤ m := ⟨_, Nat.succ_pos _, Nat.le_succ _⟩
  obtain ⟨n₀, hscale⟩ := hm₀ m hm
  refine ⟨m, hmpos, ?_⟩
  clear hm₀
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro K _ p _ _ k
  obtain ⟨R, _, _, φ, hk, univ⟩ := universal c k
  rcases subsingleton_or_nontrivial R with hs|hnt
  · refine ⟨1, fun _ => 0, one_ne_zero, Deg.one (by positivity), by simp, ?_⟩
    intro S _ _ r hr a
    obtain ⟨H, _⟩ := univ r hr
    have := H.toRingHom.codomain_trivial
    exact Subsingleton.elim _ _

  let D := n*p^m
  specialize hscale n p hn (Fact.out : p.Prime).pos
  rw [show (n : ℝ) * (p : ℝ)^m = (D : ℝ) by simp [D]] at hscale
  choose ls hl hm he using fun a => (w a).path imp φ k hk b hb (hdeg a)
    (frange (φ ∘ gen)) (by rintro _ ⟨x, rfl⟩; rw [mem_frange]; exact ⟨x, rfl⟩) D
  obtain ⟨f, hne, hf, h⟩ := hscale K (frange (φ ∘ gen)) ((card_frange _).trans hLσ)
    (frange (φ ∘ gen ∘ t))
    (by intro x; rw [mem_frange, mem_frange]; rintro ⟨i, rfl⟩; exact ⟨t i, rfl⟩)
    ⟨tab.C, hLC, fun n =>
      (tab.ratio φ (W.base.comp k) hk.symm _ (by rw [coe_frange, Set.range_comp]) n).trans
        (Nat.mul_le_mul_right _ hLt)⟩
    hLA ls (fun a => (hl a).trans (hlen a)) hm
  choose G hG hG' using h
  obtain ⟨P, hP, hdeg, eP⟩ := pilot (Nat.cast_nonneg _) hδ.le hδ' _ hne hf
  choose Q hb hs eQ using fun a => mixed (Nat.cast_nonneg _) hδ.le hδ' _ (hG a)
  refine ⟨P, Q, hP, ?_, fun a => cost hδB (hb a) (hs a), ?_⟩
  · change Deg _ (↑(_ * D)) _
    push_cast
    exact hdeg
  · intro S _ _ r hr a
    obtain ⟨H, hH⟩ := univ r hr
    rw [waeval, eP H _ (fun i => (hH _).symm),
        eQ a H, ← hG' a]
    · exact he a (G a) H r hH hr
    · exact funext fun x => (hH _).symm

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLCounts
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs
public import Mathlib.Analysis.Complex.Order
import Mathlib.Basic.Complex.BigOperators

/-!
# The smooth functions representation

Admissibility, fixed level identification and the invariant Hermitian form
in the cocompact case (used to deduce semisimplicity).
-/

@[expose] public section
noncomputable section

open Function
open scoped Topology ComplexConjugate

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [MulAction G X]
  {Γ K J : Subgroup G}
  {R : Type} [CommRing R]

namespace B

def eval (x : X) : B G X R →ₗ[R] R :=
  (LinearMap.proj x).comp forget

@[simp] lemma eval_apply (x : X) (f : B G X R) : eval x f = f.1 x := rfl

lemma mem_fixed {f : B G X R} :
    f ∈ (B G X R).Fixed K ↔ ∀ k ∈ K, ∀ x, f.1 (k • x) = f.1 x := by
  rw [Rep.mem_Fixed]
  constructor
  · intro h k hk x
    simpa [action] using congrArg (eval x) (h _ (K.inv_mem hk))
  · intro h k hk
    exact ext (h _ (K.inv_mem hk))

def fixedEquiv (hk : IsOpen (K : Set G)) :
    (B G X R).Fixed K ≃ₗ[R] (Orb X K → R) where
  toFun f := Quotient.lift f.1.1 fun _ _ e => by
    obtain ⟨k, hk, rfl⟩ := Orb.mk_eq_mk.mp (Quotient.sound e)
    exact (mem_fixed.mp f.2 k hk _).symm
  invFun v :=
    ⟨⟨v ∘ Orb.mk K, show SmoothFn G _ from
      Filter.eventually_of_mem (hk.mem_nhds K.one_mem)
        (fun k hm x => congrArg v (Orb.mk_smul hm x))⟩,
     mem_fixed.mpr (fun k hm x => congrArg v (Orb.mk_smul hm x))⟩
  left_inv _ := rfl
  right_inv _ := funext fun x => by obtain ⟨_, rfl⟩ := Orb.mk_surjective x; rfl
  map_add' _ _ := funext fun x => by obtain ⟨_, rfl⟩ := Orb.mk_surjective x; rfl
  map_smul' _ _ := funext fun x => by obtain ⟨_, rfl⟩ := Orb.mk_surjective x; rfl

@[simp] lemma fixedEquiv_mk (hk : IsOpen (K : Set G)) (f : (B G X R).Fixed K) (x : X) :
    fixedEquiv hk f (Orb.mk K x) = f.1.1 x := rfl

@[simp] lemma fixedEquiv_symm_val (hk : IsOpen (K : Set G)) (v : Orb X K → R) (x : X) :
    ((fixedEquiv hk).symm v).1.1 x = v (Orb.mk K x) := rfl

lemma translate_fixed (f : B G X R) (hf : f ∈ (B G X R).Fixed K) (g : G) :
    (B G X R).ρ g f ∈ (B G X R).Fixed (levelAt K g) :=
  mem_fixed.mpr fun k hk x => by
    simpa [action, mul_smul] using mem_fixed.mp hf _ (mem_levelAt.mp hk) (g⁻¹ • x)

end B

lemma UnifLat.adm (h : UnifLat Γ) : (B G (Z Γ) R).IsAdm where
  smooth := B.action_invariant
  finite _ hK :=
    haveI := h.finite_orb hK
    Module.Finite.equiv (B.fixedEquiv hK).symm

section

omit [TopologicalSpace G] [IsTopologicalGroup G]

lemma Orb.card_le [Finite (Orb X K)] [Finite (K ⧸ J.subgroupOf K)] :
    Nat.card (Orb X J) ≤ Nat.card (Orb X K)* J.relIndex K := by
  change _ ≤ _ * Nat.card _
  rw [← Nat.card_prod]
  choose x hx using mk_surjective (K := K) (X := X)
  let f (a : Orb X K × (K ⧸ J.subgroupOf K)) :=
    mk J (((a.2.out : K) : G)⁻¹ • x a.1)
  apply Nat.card_le_card_of_surjective f
  rintro a
  obtain ⟨y, rfl⟩ := mk_surjective a
  obtain ⟨k, hk, h⟩ := mk_eq_mk.mp (hx (mk K y)).symm
  let b : K := ⟨k, hk⟩
  let c : K ⧸ J.subgroupOf K := ↑b
  refine ⟨(mk K y, c), ?_⟩
  change mk J ((c.out:G)⁻¹ • x (mk K y)) = _
  rw [← h, ← mul_smul]
  apply mk_smul
  exact (show c.out⁻¹ * b ∈ J.subgroupOf K from
    QuotientGroup.eq.mp c.out_eq)

lemma Orb.shift_surj {g : G} (h : MapsLevel J g K) : Surjective (shift (X := X) h) := by
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective a
  exact ⟨mk J (g • x), by simp⟩

lemma Orb.period {g : G} (h : MapsLevel K g K) [Finite (Orb X K)] :
    ∃ n : ℕ, 0 < n ∧ ∀ x : X, mk K ((g^n)⁻¹ • x) = mk K x := by
  let e : Equiv.Perm (Orb X K) :=
    Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (shift_surj h))
  have he (x : X) : e (mk K x) = mk K (g⁻¹ • x) := rfl
  have it (x : X) (n : ℕ) : (e ^ n) (mk K x) = mk K ((g^n)⁻¹ • x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ, Equiv.Perm.mul_apply, ih, he, mul_inv_rev, mul_smul]
  exact ⟨orderOf e, orderOf_pos e, fun x => by rw [← it, pow_orderOf_eq_one]; rfl⟩

end

lemma UnifLat.period (h : UnifLat Γ) (hK : IsOpen (K : Set G)) {g : G} (hg : MapsLevel K g K) :
    ∃ n : ℕ, 0 < n ∧ ∀ f ∈ (B G (Z Γ) R).Fixed K, (B G (Z Γ) R).ρ (g^n) f = f := by
  have := h.finite_orb hK
  obtain ⟨n, hn, e⟩ := Orb.period (X := Z Γ) hg
  exact ⟨n, hn, fun f hf => B.ext fun x =>
    congrArg (B.fixedEquiv hK ⟨f, hf⟩) (e x)⟩

private lemma avg_eq {A C : Type} [Fintype A] [Fintype C]
    (f : A → C) (n : ℕ) (hn : (n:ℂ) ≠ 0)
    (nf : ∀ y, Nat.card {x // f x = y} = n) (s : A → ℂ) (t : C → ℂ)
    (h : ∀ x, s x = t (f x)) :
    (∑ x, s x) / Nat.card A = (∑ y, t y) / Nat.card C := by
  classical
  have na : Nat.card A = n * Nat.card C := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    simp_rw [nf]
    simp [mul_comm]
  rw [na, Nat.cast_mul, ← mul_div_mul_left (∑ y, t y) _ hn, ← Fintype.sum_fiberwise f s]

  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs =>
    enter [2, x]
    rw [h, x.property]
  rw [← nf y, Nat.card_eq_fintype_card]
  simp

private def levelForm (K : Subgroup G) [Fintype (Orb X K)] :
    B G X ℂ →ₗ⋆[ℂ] B G X ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ _ _
    (fun f g =>
      (∑ a : Orb X K, conj (B.eval a.out f) * B.eval a.out g) / Nat.card (Orb X K))
    (by intros; simp only [map_add, add_mul, Finset.sum_add_distrib, add_div])
    (by intros; simp only [map_smul, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc])
    (by intros; simp only [map_add, mul_add, Finset.sum_add_distrib, add_div])
    (by intro c f g; rw [smul_eq_mul, RingHom.id_apply, ← mul_div_assoc, Finset.mul_sum]
        simp only [map_smul, smul_eq_mul, mul_left_comm _ c])

private lemma levelForm_change [Fintype (Orb X K)] [Fintype (Orb X J)]
    (hk : K.IsCO) (hj : J.IsCO)
    (hn : Neat X K) {u : G} (hu : MapsLevel J u K)
    {f g : B G X ℂ}
    (hf : f ∈ (B G X ℂ).Fixed K) (hg : g ∈ (B G X ℂ).Fixed K) :
    levelForm J ((B G X ℂ).ρ u f) ((B G X ℂ).ρ u g) = levelForm K f g := by
  simp only [levelForm, LinearMap.mk₂'ₛₗ_apply, B.eval_apply, B.action]
  apply avg_eq (Orb.shift hu) _ (ridx_ne hj (levelAt_co hk u)) (Orb.card_shift hu hn)
  intro a
  have e : Orb.mk K (u⁻¹ • a.out) = Orb.mk K (Orb.shift hu a).out := by
    rw [← Orb.shift_mk hu, show Orb.mk J a.out = a from a.out_eq]
    exact Quotient.out_eq _ |>.symm
  exact congrArg₂ _ (congrArg (conj ·) (congrArg (B.fixedEquiv hk.isOpen ⟨f, hf⟩) e))
    (congrArg (B.fixedEquiv hk.isOpen ⟨g, hg⟩) e)

open scoped ComplexOrder

private lemma levelForm_pos [Fintype (Orb X K)]
    (hk : K.IsCO)
    {f : B G X ℂ}
    (hf : f ∈ (B G X ℂ).Fixed K) (hne : f ≠ 0) :
    0 < levelForm K f f := by
  simp only [levelForm, LinearMap.mk₂'ₛₗ_apply, B.eval_apply, ← Complex.normSq_eq_conj_mul_self]
  have : ∃ a : Orb X K, f.1 a.out ≠ 0 := by
    by_contra! hz
    apply hne
    refine B.ext fun x => ?_
    exact (congrArg (B.fixedEquiv hk.isOpen ⟨f, hf⟩) ((Orb.mk K x).out_eq.symm)).trans (hz _)
  obtain ⟨a, ha⟩ := this
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.zero_lt_real]
  have : Nonempty (Orb X K) := ⟨a⟩
  exact div_pos
    (Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨a, Finset.mem_univ _, Complex.normSq_pos.mpr ha⟩)
    (Nat.cast_pos.mpr Nat.card_pos)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

open Filter

theorem UnifLat.unitary (h : UnifLat Γ) :
    ∃ p : B G (Z Γ) ℂ →ₗ⋆[ℂ] B G (Z Γ) ℂ →ₗ[ℂ] ℂ,
    (∀ f g, conj (p f g) = p g f) ∧
    (∀ f, f ≠ 0 → 0 < p f f) ∧
    (∀ u f g, p ((B G (Z Γ) ℂ).ρ u f) ((B G (Z Γ) ℂ).ρ u g) = p f g) := by
  let X := Z Γ
  let V := B G X ℂ
  let I := {K : Subgroup G // K.IsCO ∧ Neat X K}
  have : Nonempty I := by
    obtain ⟨K, hk, hn, _⟩ := h.exists_neat univ_mem
    exact ⟨K, hk, hn⟩
  have : IsCodirectedOrder I :=
    ⟨fun (i j : I) => ⟨⟨i.1 ⊓ j.1, i.2.1.inf j.2.1, i.2.2.shrink inf_le_left⟩,
      show (_:Subgroup G) ≤ _ from inf_le_left, show (_:Subgroup G) ≤ _ from inf_le_right⟩⟩
  have : (atBot : Filter I).NeBot := by infer_instance

  let inst (i : I) : Fintype (Orb X i.1) :=
    haveI : Finite (Orb X i.1) := h.finite_orb i.2.1.isOpen
    Fintype.ofFinite _
  have fix (f : V) : ∀ᶠ i : I in atBot, f ∈ V.Fixed i.1 := by
    obtain ⟨K, hk, hn, he⟩ := h.exists_neat (B.action_invariant f)
    apply (eventually_le_atBot (⟨K, hk, hn⟩:I)).mono
    exact fun i (hi : i.1 ≤ K) => V.mem_Fixed.mpr fun _ hm => he (hi hm)
  have shift (u : G) (f g : V) (i : I)
      (hf : f ∈ V.Fixed i.1) (hg : g ∈ V.Fixed i.1) :
      ∀ᶠ j : I in atBot, levelForm j.1 (V.ρ u f) (V.ρ u g) = levelForm i.1 f g := by
    let l : I := ⟨_, levelAt_co i.2.1 u, i.2.2.levelAt u⟩
    exact (eventually_le_atBot l).mono fun j hj =>
      levelForm_change i.2.1 j.2.1 i.2.2 (le_levelAt.mp hj) hf hg

  have st (f g : V) : ∃ z, ∀ᶠ i : I in atBot, z = levelForm i.1 f g := by
    obtain ⟨i, hf, hg⟩ := ((fix f).and (fix g)).exists
    exact ⟨levelForm i.1 f g, (shift 1 f g i hf hg).mono fun _ e => by simpa using e.symm⟩
  choose p hp using st
  let P : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ _ _ p
      (fun f g k => by
        obtain ⟨i, e₁, e₂, e₃⟩ := ((hp (f+g) k).and ((hp f k).and (hp g k))).exists
        rw [e₁, e₂, e₃, map_add, LinearMap.add_apply])
      (fun c f g => by
        obtain ⟨i, e₁, e₂⟩ := ((hp (c • f) g).and (hp f g)).exists
        rw [e₁, e₂, map_smulₛₗ, LinearMap.smul_apply])
      (fun k f g => by
        obtain ⟨i, e₁, e₂, e₃⟩ := ((hp k (f+g)).and ((hp k f).and (hp k g))).exists
        rw [e₁, e₂, e₃, map_add])
      (fun c f g => by
        obtain ⟨i, e₁, e₂⟩ := ((hp f (c • g)).and (hp f g)).exists
        rw [e₁, e₂, map_smul, RingHom.id_apply])

  refine ⟨P, ?_, ?_, ?_⟩
  · intro f g
    change conj (p f g) = p g f
    obtain ⟨i, e₁, e₂⟩ := ((hp f g).and (hp g f)).exists
    rw [e₁, e₂]
    simp [levelForm, mul_comm]
  · intro f hf
    change 0 < p f f
    obtain ⟨i, e₁, e₂⟩ := ((hp f f).and (fix f)).exists
    rw [e₁]
    exact levelForm_pos i.2.1 e₂ hf
  · intro u f g
    change p (V.ρ u f) (V.ρ u g) = p f g
    obtain ⟨i, e, hf, hg⟩ := ((hp f g).and ((fix f).and (fix g))).exists
    obtain ⟨j, e', es⟩ :=
      ((hp (V.ρ u f) (V.ρ u g)).and (shift u f g i hf hg)).exists
    rw [e', es, ← e]

end OAI.NumberTheory.Transcendence.Modularity.JL

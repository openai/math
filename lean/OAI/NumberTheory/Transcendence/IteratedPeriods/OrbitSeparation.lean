module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitCertificate
import OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScaleAlgebra
import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SplitBasis
-- Private short-lift lemma; saves duplicating simultaneous approximation.
import all OAI.NumberTheory.Transcendence.MixedTate.Kalman.Exact

/-!
# Diophantine separation of 2-adic orbits

If short integral functionals that annihilate the orbit modulo a high
power of two also annihilate it exactly, the orbit lies in a controlled
integral summand. Simultaneous approximation supplies a bound on the
determinant of a frame of orbit points.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds

open Matrix Filter
open scoped Pointwise

variable {I : Type} [Fintype I]

@[expose] public section

def Separated (O : Set (I → ℤ_[2])) (a b : ℕ) : Prop :=
  ∀ x : I → ℤ, (∀ i, (x i).natAbs ≤ 2 ^ a) →
    (∀ y ∈ O, 2 ^ (a+b) ∣ (Int.cast ∘ x) ⬝ᵥ y) →
    ∀ y ∈ O, (Int.cast ∘ x) ⬝ᵥ y = 0

def HasSeparation (s : ApproximationScale ℕ) (O : ℕ → Set (I → ℤ_[2])) : Prop :=
  ∃ a b : ℕ → ℕ, s.Subpower (fun k => (2 : ℤ) ^ (a k + b k)) ∧
    ∀ᶠ k in s.u, b k * Fintype.card I < a k + b k ∧ Separated (O k) (a k) (b k)

def orbit [DecidableEq I] (Γ : Subgroup (GL I ℤ_[2])) (v : I → ℤ_[2]) : Set (I → ℤ_[2]) :=
  Set.range fun g : Γ => g.val.val *ᵥ v

end

open PeriodRelations.Orbit

/-- The common kernel of bounded integral equations admits a small integral frame. -/
lemma exists_annihilator_summand [DecidableEq I] {S : Set (I → ℤ)} {B : ℕ} (hb : ∀ x ∈ S, RowBox x B) :
    ∃ W : Summand I, SmallBasis W (spanCap (Fintype.card I) B) ∧
      ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] (y : I → R),
        y ∈ W.over R ↔ ∀ x ∈ S, (Int.cast ∘ x) ⬝ᵥ y = 0 := by
  have hf : S.Finite := by
    refine (Set.Finite.pi' (fun _ : I => Set.finite_Icc (-(B:ℤ)) B)).subset ?_
    intro x hx i
    have := hb x hx i
    constructor <;> omega
  let := hf.fintype
  let A : Matrix I S ℤ := of fun i x => x.val i
  have hab : Box A B := fun i x => hb x x.prop i
  obtain ⟨W, d, _, hs, -, hw⟩ := hab.fullSpan_small le_rfl
  refine ⟨W.dual, hw.dual, fun {R} _ _ _ y => ?_⟩
  rw [Summand.mem_over_dual, Summand.dual_dual]
  refine ⟨fun h x hx => h _ (W.map_mem_over (Int.castRingHom R) (hs.col_mem ⟨x, hx⟩)), ?_⟩
  intro h x hx
  have hh := hs.smul_mem ((dotProductBilin R R).flip y).ker 1
    (fun i => by rw [one_smul]; exact h _ i.prop) hx
  rw [one_smul] at hh
  rwa [← smul_eq_zero_iff_right hs.d_pos.ne', ← smul_dotProduct]

-- Residue test as in F/Jog (etc.), dyadic.
public lemma reduce_eq_zero_iff (n : ℕ) (z : ℤ_[2]) :
    PadicInt.toZModPow n z = 0 ↔ 2 ^ n ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Nat.cast_ofNat, Ideal.mem_span_singleton]

lemma int_norm_eq_natAbs (x : ℤ) : ‖x‖ = x.natAbs := by
  rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

variable {O : Set (I → ℤ_[2])} {a b : ℕ}

def boundedAnnihilators (O : Set (I → ℤ_[2])) (a : ℕ) : Set (I → ℤ) :=
  {x | RowBox x (2 ^ a) ∧ ∀ z ∈ O, (Int.cast ∘ x) ⬝ᵥ z = 0}

/-- A functional attaining 1 somewhere on the summand must have a good
evaluation on O. -/
lemma exists_dvd_pairing_of_separated (hgap : Separated O a b) (hlt : b * Fintype.card I < a + b)
    (p y : I → ℤ_[2]) (hy : ∀ x ∈ boundedAnnihilators O a, (Int.cast ∘ x) ⬝ᵥ y = 0)
    (hone : p ⬝ᵥ y = 1) : ∃ z ∈ O, p ⬝ᵥ z ∣ 2 ^ (a+b) := by
  by_contra! bad
  -- Otherwise p approximately annihilates. Approximate m p by short lift x.
  let f := PadicInt.toZModPow (p := 2) (a+b)
  obtain ⟨m, hpos, hm, x, hx, hxp⟩ := MixedTate.Kalman.short (show 0 < 2 ^ b by positivity) (f ∘ p)
  have test (z : I → ℤ_[2]) :
      f ((Int.cast ∘ x) ⬝ᵥ z) = m • f (p ⬝ᵥ z) := by
    have hx' : f ∘ (Int.cast ∘ x) = m • (f ∘ p) := by rw [← hxp]; ext; simp
    rw [f.map_dotProduct, f.map_dotProduct, hx', smul_dotProduct]
  have small : RowBox x (2 ^ a) := by
    intro i
    apply le_of_mul_le_mul_right _ (show 0 < 2 ^ b by positivity)
    specialize hx i
    rw [int_norm_eq_natAbs, pow_add] at hx
    exact_mod_cast hx
  -- Then x must be among the defining boundedAnnihilators of our summand.
  have eq : x ∈ boundedAnnihilators O a := by
    refine ⟨small, hgap x small (fun z hz => (reduce_eq_zero_iff ..).mp ?_)⟩
    have h : f (p ⬝ᵥ z) = 0 :=
      (reduce_eq_zero_iff ..).mpr ((ValuationRing.dvd_total ..).resolve_right (bad z hz))
    rw [test, h, smul_zero]
  -- Yet evaluation on y gives m mod modulus.
  have ht := (test y).symm
  rw [hy x eq, map_zero, hone, map_one, nsmul_one, ZMod.natCast_eq_zero_iff] at ht
  rw [← pow_mul] at hm
  exact ((Nat.le_of_dvd hpos ht).trans hm).not_gt (Nat.pow_lt_pow_right (by decide) hlt)

section Determinant

variable {J R : Type*} [Fintype J] [CommRing R] [PreValuationRing R]

lemma exists_smul_with_coordinate_one [Nonempty J] (p : J → R) :
    ∃ c : R, ∃ q : J → R, p = c • q ∧ ∃ j, q j = 1 := by
  classical
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => Ideal.span {p i}
  choose q hq using fun i => (Ideal.span_singleton_le_span_singleton.mp (hj i))
  refine ⟨p j, Function.update q j 1, funext fun i => ?_, j, Function.update_self ..⟩
  by_cases h : i = j
  · simp [h]
  · rw [Pi.smul_apply, Function.update_of_ne h]
    exact hq i

/-- Extract a good determinant when orbit detect primitive functionals. -/
lemma exists_matrix_det_dvd_pow [DecidableEq J] (S : Set (J → R)) (d : R)
    (hd : ∀ p : J → R, (∃ j, p j = 1) → ∃ z ∈ S, p ⬝ᵥ z ∣ d)
    (t : Finset J) :
    ∃ M : Matrix J J R, (∀ j ∈ t, M j ∈ S) ∧ M.det ∣ d ^ t.card := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨M, hs, hm⟩ := ih
    have : Nonempty J := ⟨j⟩
    -- Normalize cofactor functional; scalar factor c divides current determinant.
    obtain ⟨c, q, hq, hone⟩ := exists_smul_with_coordinate_one (Mᵀ.adjugate j)
    have eq z : (M.updateRow j z).det = c * (q ⬝ᵥ z) := by
      rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, mulVec, hq, smul_dotProduct]
      rfl
    have hc : c ∣ M.det := by
      exact ⟨_, by simpa only [updateRow_eq_self] using eq (M j)⟩
    -- Detect normalized functional; update row.
    obtain ⟨z, hz, hz'⟩ := hd q hone
    refine ⟨M.updateRow j z, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [updateRow_self]
      · rw [updateRow_ne (ne_of_mem_of_not_mem hi hj)]
        exact hs i hi
    · rw [eq, Finset.card_insert_of_notMem hj, pow_succ]
      exact mul_dvd_mul (hc.trans hm) hz'

end Determinant

variable [DecidableEq I]

lemma exists_summand_of_separated {Γ : Subgroup (GL I ℤ_[2])} {v : I → ℤ_[2]}
    (hgap : Separated (orbit Γ v) a b) (hlt : b * Fintype.card I < a + b) :
    ∃ W : Summand I,
      SmallBasis W (spanCap (Fintype.card I) (2 ^ a)) ∧
      (∀ z ∈ orbit Γ v, z ∈ W.over ℤ_[2]) ∧
      OrbitIndexBound W v Γ ((2 ^ (a+b)) ^ W.s.card) := by
  obtain ⟨W, hw, he⟩ := exists_annihilator_summand (S := boundedAnnihilators (orbit Γ v) a) (fun _ hx => hx.1)
  refine ⟨W, hw, fun z hz => (he z).mpr (fun _ hx => hx.2 z hz), ?_⟩
  let C := W.coord.map (Int.castRingHom ℤ_[2])
  have key (p : W.s → ℤ_[2]) (hp : ∃ j, p j = 1) :
      ∃ u ∈ C.mulVec '' orbit Γ v, p ⬝ᵥ u ∣ 2 ^ (a+b) := by
    obtain ⟨j, hj⟩ := hp
    let y : I → ℤ_[2] := mv W.incl (Pi.single j 1)
    have hc : C *ᵥ y = Pi.single j 1 := by
      rw [← mv_eq_mulVec, mv_intCast]
      exact W.coord_mv_incl _
    have hy := (he y).mp (W.mem_incl _)
    obtain ⟨z, hz, hd⟩ := exists_dvd_pairing_of_separated hgap hlt (p ᵥ* C) y hy
      (by rwa [← dotProduct_mulVec, hc, dotProduct_single_one])
    exact ⟨_, ⟨_, hz, rfl⟩, by rwa [dotProduct_mulVec]⟩
  obtain ⟨M, hs, hm⟩ := exists_matrix_det_dvd_pow _ _ key Finset.univ
  have ex (j : W.s) : ∃ g : Γ, C *ᵥ (g.val.val *ᵥ v) = M j := by
    obtain ⟨_, ⟨g, rfl⟩, h⟩ := hs j (Finset.mem_univ j)
    exact ⟨g, h⟩
  choose g hg using ex
  refine ⟨g, ?_⟩
  rw [show (of fun j => C *ᵥ ((g j).val.val *ᵥ v)) = M by ext i; exact congrFun (hg i) _]
  simpa using hm

lemma subpower_spanCap (N : ℕ) (s : ApproximationScale ℕ) (a b : ℕ → ℕ)
    (h : s.Subpower (fun k => (2 : ℤ) ^ (a k + b k))) :
    s.Subpower (fun k => (spanCap N (2 ^ a k) : ℤ)) := by
  have ha : s.Subpower (fun k => (2 : ℤ) ^ a k) := by
    refine h.mono (.of_forall fun k => ?_)
    rw [norm_pow, norm_pow]
    exact pow_le_pow_right₀ (by norm_num [Int.norm_eq_abs]) (Nat.le_add_right ..)
  have hx := ha.add (s.subpower_const (1 : ℤ))
  simp only [spanCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact (((s.subpower_const _).mul hx).add
    ((s.subpower_const _).mul (((s.subpower_const _).mul hx).pow N))).add (s.subpower_const _)

lemma subpowerFrame_of_smallBasis (s : ApproximationScale ℕ) (W : ℕ → Summand I) (B : ℕ → ℕ)
    (hb : s.Subpower fun k => (B k : ℤ))
    (hw : ∀ᶠ k in s.u, SmallBasis (W k) (B k)) :
    SubpowerFrame s (fun k => (W k).B) := by
  constructor <;> intro i j <;>
    refine hb.mono (hw.mono fun k hk => ?_) <;>
    rw [Int.norm_natCast, int_norm_eq_natAbs, Nat.cast_le]
  · exact hk.fwd i j
  · exact hk.inv i j

public theorem HasSeparation.orbitCertificate {s : ApproximationScale ℕ} {H : ℕ → Subgroup (GL I ℂ)}
    {Γ : ℕ → Subgroup (GL I ℤ_[2])} {e : I → ℤ}
    (h : HasSeparation s fun k => orbit (Γ k) (Int.cast ∘ e))
    (hcal : ∀ᶠ k in s.u, ∀ W : Summand I, ∀ d : ℤ, d ≠ 0 →
        (∀ z ∈ orbit (Γ k) (Int.cast ∘ e), z ∈ W.over ℤ_[2]) →
        OrbitIndexBound W (Int.cast ∘ e) (Γ k) d →
        W.over ℂ = Submodule.span ℂ (SetLike.coe (H k) • ({Int.cast ∘ e} : Set (I → ℂ)))) :
    OrbitCertificate s H Γ e := by
  obtain ⟨a, b, hs, h⟩ := h
  have : Nonempty (Summand I) := ⟨.empty I⟩
  choose! W hw using fun k => exists_summand_of_separated (Γ := Γ k) (v := Int.cast ∘ e)
      (a := a k) (b := b k)
  obtain ⟨J, hJ⟩ : ∃ J, ∀ᶠ k in s.u, (W k).s = J :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  refine ⟨J, _, _, subpowerFrame_of_smallBasis s W _ (subpower_spanCap _ s a b hs)
    (h.mono fun k hk => (hw k hk.2 hk.1).1), hs.pow J.card, ?_⟩
  filter_upwards [h, hcal, hJ] with k hk hc he
  obtain ⟨-, hm, hv⟩ := hw k hk.2 hk.1
  subst J
  exact ⟨hc _ _ (by positivity) hm hv, by positivity, hv⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds

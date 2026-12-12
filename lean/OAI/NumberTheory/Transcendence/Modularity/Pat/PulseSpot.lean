module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Global
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiInterface
import OAI.NumberTheory.Transcendence.Modularity.Galois.Eisen

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar

variable {p : Primes}

inductive Spot
  | tAt (q : Primes)
  | sAt (q : Primes)
  | wAt (q : Primes)

/-- Observe T,S almost everywhere and W for the sign constraints. -/
def observe (s : Signs) : Filter Spot :=
  (cofinite.map .tAt ⊔ cofinite.map .sAt) ⊔
    𝓟 (Spot.wAt '' Function.support s)

theorem observe_iff {s : Signs} {P : Spot → Prop} :
    (∀ᶠ a in observe s, P a) ↔
      (∀ᶠ q in cofinite, P (.tAt q)) ∧
      (∀ᶠ q in cofinite, P (.sAt q)) ∧
      ∀ q, s q ≠ 0 → P (.wAt q) := by
  simp [observe, eventually_sup, and_assoc]

theorem observe_zero (s : Signs) :
    observe 0 ≤ observe s := by
  intro U h
  change ∀ᶠ a in observe 0, a ∈ U
  obtain ⟨a,b,-⟩ := observe_iff.mp (show ∀ᶠ a in observe s, a ∈ U from h)
  exact observe_iff.mpr ⟨a,b,by simp⟩

namespace Spot

def prime : Spot → Primes
 | .tAt q | .sAt q | .wAt q => q

def center (ρ : Res p) (signs : Signs) : Spot → ℤ
 | .tAt q => (ρ.tr (FrobQ q)).val
 | .sAt _ => 1
 | .wAt q => -signs q

end Spot

variable {R S V Z : Type} [CommRing R] [CommRing S]
  [AddCommGroup V] [AddCommGroup Z] [Module R V] [Module S Z]

namespace Spot

/-- Operators on any representation. -/
def op (a : Spot) (π : Rep.{0} R GLAd) : Module.End R π :=
  match a with
  | .tAt q => opT π q
  | .sAt q => opS π q
  | .wAt q => opW π q

theorem map_op (a : Spot) (π : Rep.{0} R GLAd) (σ : Rep.{0} S GLAd)
    {F : Type} [FunLike F π σ] [AddMonoidHomClass F π σ] (f : F) (x : π)
    (h : ∀ g, f (π.ρ (single a.prime g) x) = σ.ρ (single a.prime g) (f x)) :
    f (a.op π x) = a.op σ (f x) := by
  cases a
  · exact map_opT _ _ _ _ _ h
  · exact h _
  · exact h _

theorem op_local (a : Spot) (π : Rep.{0} R GLAd) :
    a.op π ∈ localAlg π a.prime := by
  cases a
  · exact local_opT ..
  · exact local_opS ..
  · exact local_opW ..

/-- Operator on symbols by pure shifts. -/
abbrev move (a : Spot) (R : Type) [CommRing R] {V : Type} [AddCommGroup V] [Module R V] :
    Module.End R (Ind → V) :=
  a.op (raw R V)

variable (R S)

theorem map_move (a : Spot) {F : Type} [FunLike F V Z] [AddMonoidHomClass F V Z]
    (f : F) (x : Ind → V) :
    f ∘ (a.move R x) = a.move S (f ∘ x) :=
  a.map_op (raw R V) (raw S Z)
    (AddMonoidHom.compLeft (AddMonoidHomClass.toAddMonoidHom f) Ind) x fun _ => rfl

theorem map_pow (a : Spot) {F : Type} [FunLike F V Z] [AddMonoidHomClass F V Z]
    (f : F) (x : Ind → V) (c : ℤ) (n : ℕ) :
    f ∘ (((a.move (V := V) R - (c : R) • 1)^n) x) =
      ((a.move (V := Z) S - (c : S) • 1)^n) (f ∘ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    generalize (((a.move (V := V) R - (c : R) • 1)^n) x) = y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      ← map_move R S]
    ext
    simp [Int.cast_smul_eq_zsmul]

end Spot

variable {ρ : Res p} {s : Signs}
variable {t : Test R GLAd}

section Primary

/-- Simultaneous generalized eigenspace. -/
def primary (ρ : Res p) (s : Signs) (R : Type) [CommRing R]
    (V : Type) [AddCommGroup V] [Module R V] :
    Submodule R (Ind → V) where
  carrier := {x | ∀ᶠ a in observe s, x ∈ (a.move (V := V) R).maxGenEigenspace (a.center ρ s : R)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq] at *
    exact Eventually.of_forall fun _ => Submodule.zero_mem _
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    exact (Eventually.and hx hy).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' c _ hx := by
    simp only [Set.mem_ofPred_eq] at *
    exact Eventually.mono hx fun _ h => Submodule.smul_mem _ c h

theorem mem_primary {x : Ind → V} :
    x ∈ primary ρ s R V ↔ ∀ᶠ a in observe s, x ∈ (a.move R).maxGenEigenspace (a.center ρ s : R) :=
  Iff.rfl

theorem primary_of_eigen {x : Ind → V}
    (h : ∀ᶠ a in observe s, a.move R x = (a.center ρ s : R) • x) :
    x ∈ primary ρ s R V := by
  rw [mem_primary]
  filter_upwards [h] with a ha
  exact (Module.End.mem_maxGenEigenspace ..).mpr ⟨1, by simp [ha]⟩

theorem primary_zero : primary ρ s R V ≤ primary ρ 0 R V := by
  intro x hx
  rw [mem_primary, observe_iff] at *
  exact ⟨hx.1, hx.2.1, by simp⟩

theorem map_primary (S : Type) [CommRing S] [Module S Z] {x : Ind → V}
    {F : Type} [FunLike F V Z] [AddMonoidHomClass F V Z] (f : F)
    (hx : x ∈ primary ρ s R V) :
    f ∘ x ∈ primary ρ s S Z := by
  rw [mem_primary] at hx ⊢
  filter_upwards [hx] with a ha
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace ..).mp ha
  refine (Module.End.mem_maxGenEigenspace ..).mpr ⟨n, ?_⟩
  rw [← a.map_pow R S, hn]
  exact funext fun _ => map_zero f

end Primary

/-- Storage for a symbol, indices transversal to coefficient rings. -/
abbrev Strip (m : ℕ) (J R : Type) := Fin (m+1) → J → R
abbrev Sheet (m : ℕ) (J R : Type) := Ind → Strip m J R

variable {m i : ℕ} {J : Type}

/-- Entrywise base change. -/
abbrev changeBy (f : R →+* S) : Sheet m J R →ₛₗ[f] Sheet m J S :=
  compV (gridMap f) Ind

theorem changeBy_apply (f : R →+* S) (x : Sheet m J R) (a b c) :
    changeBy f x a b c = f (x a b c) := rfl

theorem changeBy_injective {f : R →+* S} (h : Function.Injective f) :
    Function.Injective (changeBy (m := m) (J := J) f) :=
  compV_injective (gridMap_injective h) _

theorem changeBy_move (f : R →+* S) (x : Sheet m J R) (a : Spot) :
    changeBy f (a.move R x) = a.move S (changeBy f x) :=
  a.map_move R S (gridMap f) x

theorem Signed_le (ht : Signed p t s) : t.H ≤ K :=
  ht.tidy.trans (Kp_le _)

/-- Symbol condition used throughout. -/
abbrev sheets (p : Primes) (m i : ℕ) (cs : ℤ_[p] →+* R) (t : Test R GLAd) (hk : t.H ≤ K) :
    Submodule R (Sheet m t.IX R) :=
  Symbols (ww p m i cs t hk)

variable {cs : ℤ_[p] →+* R} {cs' : ℤ_[p] →+* S} {hk : t.H ≤ K}

theorem sheets_map (f : R →+* S) (h : f.comp cs = cs') {x}
    (hx : x ∈ sheets p m i cs t hk) :
    changeBy f x ∈ sheets p m i cs' (t.map f) hk :=
  ww_map_symbols _ _ _ _ _ _ f h hx

theorem sheets_map_iff (f : R →+* S) (h : f.comp cs = cs')
    (hinj : Function.Injective f) {x} :
    changeBy f x ∈ sheets p m i cs' (t.map f) hk ↔ x ∈ sheets p m i cs t hk :=
  ww_map_symbols_iff _ _ _ _ _ _ f h hinj

/-- Primary sheets. -/
def band (ρ : Res p) (s : Signs) (m i : ℕ) (cs : ℤ_[p] →+* R)
    (t : Test R GLAd) (hk : t.H ≤ K) :=
  sheets p m i cs t hk ⊓ primary ρ s R _

theorem mem_band {x} :
    x ∈ band ρ s m i cs t hk ↔ x ∈ sheets p m i cs t hk ∧ x ∈ primary ρ s R _ := Iff.rfl

theorem band_map (f : R →+* S) (h : f.comp cs = cs') {x}
    (hx : x ∈ band ρ s m i cs t hk) :
    changeBy f x ∈ band ρ s m i cs' (t.map f) hk :=
  ⟨sheets_map f h hx.1, map_primary _ (gridMap f) hx.2⟩

/-- Condition at a spherical prime for our spots. -/
structure Plain (p : Primes) (s : Signs) (t : Test R GLAd) (q : Primes) : Prop where
  ne : p ≠ q
  unsigned : s q = 0
  ker (g) : g ∈ GLq.K q → single q g ∈ t.ker

namespace Spot

/-- Test condition on a spot. -/
def Usable (p : Primes) (s : Signs) (t : Test R GLAd) : Spot → Prop
  | .tAt q | .sAt q => Plain p s t q
  | .wAt q => s q ≠ 0

end Spot

theorem Plain.map (f : R →+* S) {q} (h : Plain p s t q) : Plain p s (t.map f) q :=
  ⟨h.ne, h.unsigned, fun g hg => t.ker_le_map_ker f (h.ker g hg)⟩

theorem eventually_plain (ht : Signed p t s) :
    ∀ᶠ q in cofinite, Plain p s t q := by
  have h : ∀ᶠ q in cofinite, s q = 0 := ht.finite
  filter_upwards [eventually_cofinite_ne p, h, Modularity.R.eventually_single _ t.ker_co.nhds]
    with q hq hs hk
  exact ⟨hq.symm, hs, hk⟩

theorem eventually_usable (ht : Signed p t s) :
    ∀ᶠ a in observe s, a.Usable p s t :=
  observe_iff.mpr ⟨eventually_plain ht, eventually_plain ht, fun _ => id⟩

theorem signed_ne (ht : Signed p t s) {q} (h : s q ≠ 0) : p ≠ q :=
  fun e => h (e ▸ ht.tame)

theorem sheets_opW (ht : Signed p t s) {q} (hq : s q ≠ 0) {x}
    (hx : x ∈ sheets p m i cs t hk) :
    opW (raw R _) q x ∈ sheets p m i cs t hk := by
  let w := single q (GLq.W q)
  have wp : w p = 1 := Modularity.R.single_ne _ (signed_ne ht hq) _
  rw [sheets, mem_symbols] at hx ⊢
  refine ⟨hx.1.shift _, ?_⟩
  intro a g h
  obtain ⟨k,eK,eρ⟩ := ht.conj q hq h⁻¹
  have hp : (h⁻¹).val p = k.val p := by
    have := congrArg (fun g : GLAd => g p) eK
    change (h⁻¹).val p * w p = w p * k.val p at this
    simpa [wp] using this
  have e : h.val * w = w * k.val⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, show w * k.val = h.val⁻¹ * w from eK.symm,
      mul_inv_cancel_left]
  change x (a, (g * h.val) * w) = _
  rw [mul_assoc, e, ← mul_assoc, show k.val⁻¹ = (k⁻¹).val from rfl,
    hx.2, inv_inv, ww_congr _ _ _ _ _ _ hp eρ]
  rfl

namespace Spot.Usable

variable {a b : Spot}

theorem map (f : R →+* S) (ha : a.Usable p s t) : a.Usable p s (t.map f) := by
  cases a
  · exact Plain.map f ha
  · exact Plain.map f ha
  · exact ha

theorem ne (ha : a.Usable p s t) (ht : Signed p t s) : p ≠ a.prime := by
  cases a
  · exact Plain.ne ha
  · exact Plain.ne ha
  · exact signed_ne ht ha

theorem sheets_move [GLq.Hecke] (ha : a.Usable p s t) (ht : Signed p t s) {x}
    (hx : x ∈ sheets p m i cs t hk) :
    a.move R x ∈ sheets p m i cs t hk := by
  cases a
  · exact opT_ww (Plain.ne ha) (Plain.ker ha) hx
  · exact opS_symbols _ hx
  · exact sheets_opW ht ha hx

theorem commute (ha : a.Usable p s t) (hb : b.Usable p s t)
    (π : Rep.{0} S GLAd) :
    Commute (a.op π) (b.op π) := by
  by_cases e : a.prime = b.prime
  · cases a <;> cases b <;> cases e
    all_goals try exact Commute.refl _
    all_goals try exact (ha (Plain.unsigned hb)).elim
    all_goals try exact (hb (Plain.unsigned ha)).elim
    · exact commute_opT_opS ..
    · exact (commute_opT_opS ..).symm
  · exact commute_local_local π e (a.op_local π) (b.op_local π)

theorem commute_move (ha : a.Usable p s t) (hb : b.Usable p s t) :
    Commute (a.move (V := Z) S) (b.move S) :=
  ha.commute hb _

end Spot.Usable

open Polynomial

/-! ## Saturation by p-adic corrections

Here is the lemma we'll use to clean up lifts. Say we have
some points (e.g., images of lifts in a given specialization)
closed under sufficiently small corrections in individual spot operators.
That is, for observed a you can apply P(a) for any ℤp-polynomial
congruent to one at high order near a's center.

We want a point in a certain target subspace. This is possible
if the spot conditions characterize that subspace in a suitable sense:
start with the target and close up by saturation in operators
(a - z) for all z not close to a's center. If this must give
everything, for any acceptable set of spots, we have a solution.

We avoid finiteness hypotheses in this lemma by saturating directly
using allowable corrections.
-/

private theorem correction (c : ℤ) (z : ℂ) (hz : ¬Close p z c) (n : ℕ) :
    ∃ P : ℤ_[p][X], (X - C (c : ℤ_[p]))^n ∣ P - 1 ∧
      X - C z ∣ P.map (algebraMap _ ℂ) := by
  rw [Close, not_lt] at hz
  let y := (z - c)^n
  have hy : 1 ≤ pnorm p y := by
    unfold y
    rw [map_pow]
    exact one_le_pow₀ hz
  have hy' : y ≠ 0 := by
    intro h
    norm_num [h] at hy
  have hi : Integral p y⁻¹ := by
    rw [Integral, map_inv₀]
    exact inv_le_one_of_one_le₀ hy
  obtain ⟨u, hu⟩ := hi.exists_oToC
  have : IsIntegral ℤ_[p] y⁻¹ := hu ▸
    (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) u).map (IsScalarTower.toAlgHom ℤ_[p] _ ℂ)
  obtain ⟨P,hP,h0⟩ := this
  refine ⟨P.reverse.comp ((X - C (c : ℤ_[p]))^n), ?_, ?_⟩
  · obtain ⟨Q,hQ⟩ : X ∣ P.reverse - 1 :=
      X_dvd_iff.mpr (by rw [coeff_sub, coeff_zero_reverse, hP, coeff_one_zero, sub_self])
    rw [← one_comp (p := ((X - C (c : ℤ_[p]))^n)), ← sub_comp, hQ,
      mul_comp, X_comp]
    exact dvd_mul_right ..
  rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap, aeval_comp,
    map_pow, map_sub, aeval_X, aeval_C, map_intCast]
  let := invertibleOfNonzero (inv_ne_zero hy')
  have h := (eval₂_reverse_eq_zero_iff (algebraMap ℤ_[p] ℂ) y⁻¹ P).mpr h0
  rw [invOf_eq_inv, inv_inv] at h
  exact h

theorem stable_adjoin {M : Submodule R V} {S : Set (Module.End R V)}
    (h : ∀ f ∈ S, ∀ x ∈ M, f x ∈ M) {f} (hf : f ∈ Algebra.adjoin R S) :
    ∀ x ∈ M, f x ∈ M := by
  induction hf using Algebra.adjoin_induction with
  | mem => exact h _ ‹_›
  | algebraMap => exact fun _ hx => M.smul_mem _ hx
  | add _ _ _ _ i j => exact fun _ hx => add_mem (i _ hx) (j _ hx)
  | mul _ _ _ _ i j => exact fun _ hx => i _ (j _ hx)

theorem stable_poly {M : Submodule R V} {f : Module.End R V}
    (h : ∀ x ∈ M, f x ∈ M) (P : R[X]) :
    ∀ x ∈ M, (aeval f P) x ∈ M :=
  stable_adjoin (S := {f}) (by simpa)
    (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨_, rfl⟩)

/-- Saturated for linear factors with root far from target. -/
def Absorbs (ρ : Res p) (s : Signs) {V : Type} [AddCommGroup V] [Module ℂ V]
    (N : Submodule ℂ (Ind → V)) : Prop :=
  ∀ᶠ a in observe s, ∀ z : ℂ, ¬Close p z (a.center ρ s) →
    ∀ x, a.move ℂ x - z • x ∈ N → x ∈ N

theorem saturate {t : Test ℂ GLAd} (ht : Signed p t s)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (M : Submodule ℂ (Ind → Z)) (D : Set (Ind → Z))
    (hm : ∀ a : Spot, a.Usable p s t → ∀ x ∈ M, a.move ℂ x ∈ M)
    (hd : ∀ᶠ a : Spot in observe s, ∃ n : ℕ, ∀ P : ℤ_[p][X],
      (X - C (a.center ρ s : ℤ_[p])) ^ n ∣ P - 1 →
      ∀ x ∈ D, aeval (a.move (V := Z) ℂ) (P.map (algebraMap _ ℂ)) x ∈ D)
    {x} (hx : x ∈ D)
    (hsat : ∀ N, M ≤ N → Absorbs ρ s N → x ∈ N) :
    ∃ y ∈ D, y ∈ M := by
  let S := (fun a : Spot => a.move (V := Z) ℂ) '' {a | a.Usable p s t}
  let A := Algebra.adjoin ℂ S
  have stable {f} (hf : f ∈ A) : ∀ y ∈ M, f y ∈ M :=
    stable_adjoin (by rintro _ ⟨a,ha,rfl⟩; exact hm a ha) hf
  have com {f g} (hf : f ∈ A) (hg : g ∈ A) : f * g = g * f :=
    have pairwise : S.Pairwise Commute := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
      exact Spot.Usable.commute_move (Z := Z) ha hb
    have ca : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℂ pairwise
    congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨f,hf⟩ : A) ⟨g,hg⟩)
  let N : Submodule ℂ (Ind → Z) := {
    carrier := {y | ∃ f ∈ A, Set.MapsTo f D D ∧ f y ∈ M}
    zero_mem' := ⟨1, one_mem _, fun _ => id, M.zero_mem⟩
    add_mem' := by
      rintro y z ⟨f,hf,fd,fm⟩ ⟨g,hg,gd,gm⟩
      refine ⟨f*g, mul_mem hf hg, fd.comp gd, ?_⟩
      rw [map_add]
      exact add_mem (by rw [com hf hg]; exact stable hg _ fm) (stable hf _ gm)
    smul_mem' := by
      rintro c y ⟨f,hf,fd,fm⟩
      exact ⟨f,hf,fd,by rw [map_smul]; exact M.smul_mem _ fm⟩
  }
  suffices x ∈ N by
    obtain ⟨f,-,fd,fm⟩ := this
    exact ⟨_, fd hx, fm⟩
  refine hsat N (fun _ h => ⟨1, one_mem _, fun _ => id,h⟩) ?_
  unfold Absorbs
  filter_upwards [hd, eventually_usable ht] with a ad ha z hz y hy
  let T := a.move (V := Z) ℂ
  have Tpoly (P : ℂ[X]) : aeval T P ∈ A := by
    have h : aeval T P ∈ Algebra.adjoin ℂ ({T} : Set (Module.End ℂ (Ind → Z))) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ⟨a,ha,rfl⟩ : {T} ⊆ S) h
  obtain ⟨f,hf,fd,fm⟩ := hy
  obtain ⟨n,hn⟩ := ad
  obtain ⟨P,hP,Q,hQ⟩ := correction _ _ hz n
  refine ⟨f * aeval T (P.map (algebraMap _ ℂ)), mul_mem hf (Tpoly _),
    fun _ h => fd (hn P hP _ h), ?_⟩
  rw [hQ, mul_comm _ Q, map_mul, ← mul_assoc, com hf (Tpoly Q), mul_assoc,
    map_sub, aeval_X, aeval_C]
  exact stable (Tpoly Q) _ fm

/-! ## Exact lifting of primary elements -/

theorem auxiliary [FrobeniusDensity]
    (ht : Signed p t s) (hρ : ρ.Good) {P : Spot → Prop}
    (h : ∀ᶠ a in observe s, P a) :
    ∃ N : ℕ, N ≠ 0 ∧ Kp N ≤ t.ker ∧
      ∃ q : Primes, q.val ≡ 1 [MOD N] ∧ Plain p s t q ∧ P (.tAt q) ∧
        (q.val : ZMod p) = 1 ∧ ρ.tr (FrobQ q) ≠ 2 := by
  obtain ⟨N,hN,hk⟩ := Kp_basis.mem_iff.mp t.ker_co.nhds
  obtain ⟨q,⟨hq,hpq⟩,he,hn⟩ := hρ.exists_aux _
    ((eventually_plain ht).and (observe_iff.mp h).1) (mul_ne_zero hN p.prop.ne_zero)
  exact ⟨N,hN,hk,q,he.of_dvd (dvd_mul_right ..),hq,hpq,
    by simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (he.of_dvd (dvd_mul_left ..)),hn⟩

private theorem fix_poly {f : Module.End R V} {x} {c : R} {n : ℕ}
    (hn : ((f - c • 1)^n) x = 0)
    {P : R[X]} (hp : (X - C c)^n ∣ P - 1) :
    aeval f P x = x := by
  have h : aeval f (P - 1) x = 0 := by
    obtain ⟨Q,hq⟩ := hp
    rw [hq, mul_comm, map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply, hn, map_zero]
  simpa [sub_eq_zero] using h

private theorem coprime (cs : ℤ_[p] →+* R) {c : ℤ} (hne : (c : ZMod p) ≠ 2)
    {q : Primes} (he : (q.val : ZMod p) = 1) (m i : ℕ) :
    IsCoprime (X - C (c : R)) (obstruction R q m i) := by
  refine IsCoprime.prod_right fun j _ => isCoprime_X_sub_C_of_isUnit_sub ?_
  rw [← map_intCast cs, ← map_natCast cs, ← map_sub]
  apply IsUnit.map
  apply IsLocalHom.map_nonunit (S := ZMod p) (f := PadicInt.toZMod (p := p))
  rw [map_sub, map_intCast, map_natCast]
  simpa [obstructionRoot, he, one_add_one_eq_two, sub_eq_zero]

theorem lift_primary [FrobeniusDensity] [GLq.Hecke] [SymbolLifting]
    (ht : Signed p t s) (hρ : ρ.Good)
    (f : R →+* S) (hf : f.comp cs = cs') (hs : Function.Surjective f)
    {y} (hy : y ∈ band ρ s m i cs' (t.map f) hk) :
    ∃ x ∈ sheets p m i cs t hk, changeBy f x = y := by
  obtain ⟨N,hN,hkN,q,hq,hp,h,e,hne⟩ :=
    auxiliary ht hρ (mem_primary.mp hy.2)
  let T := (Spot.tAt q).move (V := Strip m (t.map f).IX S) S
  let c := (Spot.tAt q).center ρ s
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ((T - (c : S) • 1)^n) y = 0 :=
    (Module.End.mem_maxGenEigenspace ..).mp h
  have hc : (c : ZMod p) ≠ 2 := by simpa [c, Spot.center]
  obtain ⟨A,B,hB⟩ := (coprime cs' hc e m i).pow_left (m := n)
  have ht' : 3 ≤ p.val ^ 2 := by nlinarith [p.prop.two_le]
  have hu : (Spot.tAt q).Usable p s (t.map f) := hp.map f
  have hy' : aeval T B y ∈ sheets p m i cs' (t.map f) hk :=
    stable_poly (fun _ => hu.sheets_move (ht.map f)) B y hy.1
  obtain ⟨x,hx,hxx⟩ := lift_ww ht' ht.tidy hN hkN hp.ne hq hf hs hy'
  refine ⟨x,hx,hxx.trans ?_⟩
  change aeval T (obstruction S q m i) (aeval T B y) = _
  rw [← Module.End.mul_apply, ← map_mul]
  apply fix_poly hn
  rw [mul_comm, ← hB, sub_add_eq_sub_sub_swap]
  simp

/-! ## Simultaneous clean lifting -/

theorem changeBy_aeval (f : R →+* S) (hf : f.comp cs = cs') (a : Spot)
    (x : Sheet m J R) (P : ℤ_[p][X]) :
    changeBy f (aeval (a.move (V := Strip m J R) R) (P.map cs) x) =
      aeval (a.move (V := Strip m J S) S) (P.map cs') (changeBy f x) := by
  induction P using Polynomial.induction_on with
  | C c =>
    subst cs'
    simp [Algebra.algebraMap_eq_smul_one]
  | add _ _ h k => simp [h, k]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, mul_comm]
    rw [Polynomial.map_mul, Polynomial.map_mul (p := X),
      map_mul, map_mul (aeval (a.move (V := Strip m J S) S)), map_X, map_X,
      aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, changeBy_move, h]

/-- Simultaneous clean lifting. An abstract target M is supplied at each
specialization, with stability and saturation hypotheses. Later this
will be the appropriate residual cuspidal space via the Eichler injection.
-/
theorem lift_clean [FrobeniusDensity] [GLq.Hecke] [SymbolLifting]
    (ht : Signed p t s) (hρ : ρ.Good)
    (f : R →+* S) (hf : f.comp cs = cs') (hs : Function.Surjective f)
    {I : Type} [Finite I] (j : I → R →+* ℂ) (hj : ∀ r, (j r).comp cs = algebraMap _ _)
    (M : I → Submodule ℂ (Sheet m t.IX ℂ))
    (stable : ∀ r (a : Spot), a.Usable p s (t.map (j r)) → ∀ x ∈ M r, a.move ℂ x ∈ M r)
    (sat : ∀ r N, M r ≤ N → Absorbs ρ s N →
      sheets p m i (algebraMap _ ℂ) (t.map (j r)) hk ≤ N)
    {y} (hy : y ∈ band ρ s m i cs' (t.map f) hk) :
    ∃ x ∈ sheets p m i cs t hk, changeBy f x = y ∧ ∀ r, changeBy (j r) x ∈ M r := by
  suffices h : ∀ u : Set I, ∃ x ∈ sheets p m i cs t hk, changeBy f x = y ∧
      ∀ r ∈ u, changeBy (j r) x ∈ M r by
    simpa using h Set.univ
  intro u
  induction u, u.toFinite using Set.Finite.induction_on with
  | empty => simpa using lift_primary ht hρ f hf hs hy
  | @insert r u _ _ ih =>
    obtain ⟨x,hx,ex,kx⟩ := ih
    let D := changeBy (j r) '' {z | z ∈ sheets p m i cs t hk ∧ changeBy f z = y ∧
      ∀ l ∈ u, changeBy (j l) z ∈ M l}
    suffices ∃ z ∈ D, z ∈ M r by
      obtain ⟨_,⟨v,⟨hv,ev,kv⟩,rfl⟩,z⟩ := this
      exact ⟨v,hv,ev,Set.forall_mem_insert.mpr ⟨z,kv⟩⟩
    refine saturate (ρ := ρ) (ht.map (j r)) _ D (stable r) ?_
      ⟨x,⟨hx,ex,kx⟩,rfl⟩ (fun N le ha => sat r N le ha (sheets_map _ (hj r) hx))
    filter_upwards [eventually_usable ht, mem_primary.mp hy.2] with a ha h
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace ..).mp h
    refine ⟨n, ?_⟩
    rintro P hP _ ⟨v,⟨hv,ev,kv⟩,rfl⟩
    refine ⟨_, ⟨?_, ?_,fun l hl => ?_⟩, changeBy_aeval _ (hj r) a v P⟩
    · exact stable_poly (fun _ => ha.sheets_move ht) _ v hv
    · rw [changeBy_aeval f hf, ev]
      refine fix_poly hn ?_
      simpa using Polynomial.map_dvd cs' hP
    · rw [changeBy_aeval _ (hj l)]
      exact stable_poly (stable l a (ha.map _)) _ _ (kv l hl)

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

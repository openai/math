module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
public import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Matching sheets over an ultrametric disk

Two geometric points are disk-matched when all regular function values at the second
are obtained by summing Taylor series at the first, with no choice of path.
Elementary properties here; existence over suitable disks as a separate result
(`DiskKit`, interface here).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open Filter
open scoped Topology

/-- If `b` are translated coefficients at `x`, translating the argument
again by `y` is equivalent to just translating by `x+y`, on the
closed disk on which the series converges. Stated in evaluation form. -/
theorem hasSum_translate_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {x y : K} {a b : ℕ → K} (hy : ‖y‖ ≤ ‖x‖)
    (hb : ∀ i, HasSum (fun j => j.choose i * x ^ (j - i) * a j) (b i)) (r : K) :
    HasSum (fun i => b i * y^i) r ↔ HasSum (fun j => a j * (x+y)^j) r := by
  let f : ℕ × ℕ → K := fun (i, j) => j.choose i * x ^ (j - i) * a j * y^i
  have hf : Summable f := by
    have hm : Tendsto (fun t : ℕ × ℕ => max t.1 t.2) cofinite atTop := by
      apply tendsto_atTop.mpr
      intro n
      apply Filter.eventually_cofinite.mpr
      exact ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset fun t h =>
        max_lt_iff.mp (lt_of_not_ge h)
    have ht : Tendsto (fun j => ‖x ^ j * a j‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      simpa using (hb 0).summable.tendsto_atTop_zero
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    refine squeeze_zero_norm' (Filter.Eventually.of_forall ?_) (ht.comp hm)

    rintro ⟨i,j⟩
    rcases le_or_gt i j with hij | hij
    · simp only [f, Function.comp_apply, max_eq_right hij, norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖x‖^(j-i) * ‖a j‖ * ‖x‖^i := by
          gcongr
          exact IsUltrametricDist.norm_natCast_le_one K _
        _ = _ := by
          rw [one_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hij]
    · simp [f, Nat.choose_eq_zero_of_lt hij]
      positivity
  have h₁ : HasSum (fun i => b i * y^i) (∑' t, f t) :=
    hf.hasSum.prod_fiberwise fun i => (hb i).mul_right _
  have h₂ : HasSum (fun j => a j * (x+y)^j) (∑' t, f t) := by
    apply ((Equiv.prodComm _ _).hasSum_iff.mpr hf.hasSum).prod_fiberwise
    intro j
    have e : a j * (x+y)^j = ∑ i ∈ Finset.range (j+1), f (i,j) := by
      rw [add_comm, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      ring
    rw [e]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hij : j < i := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hi))
    show f (i,j) = 0
    simp [f, Nat.choose_eq_zero_of_lt hij]
  exact ⟨fun h => h.unique h₁ ▸ h₂, fun h => h.unique h₂ ▸ h₁⟩

namespace Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

theorem hasse_hasse [CharZero k] (i j : ℕ) (a : A) :
    A.hasse i (A.hasse j a) = (i+j).choose j * A.hasse (i+j) a := by
  have e := Function.iterate_add_apply (A.δ : A → A) i j a
  rw [iterate_δ, iterate_δ, iterate_δ, ← nsmul_eq_mul j.factorial, map_nsmul, nsmul_eq_mul] at e
  apply smul_right_injective A (show (i.factorial : k) * j.factorial ≠ 0 by simp [Nat.factorial_ne_zero])
  beta_reduce
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast]
  rw [← Nat.add_choose_mul_factorial_mul_factorial] at e
  push_cast at e
  linear_combination -e

open PowerSeries

variable {Ω : Type} [NormedField Ω] {ι : k →+* Ω} {x y z : Ω}

/-- Sheet matching by Taylor evaluation. -/
def DiskMatch (p : A.Fiber ι x) (q : A.Fiber ι y) : Prop :=
  ∀ a : A, HasSum (fun i => coeff i (A.taylor p.val a) * (y-x)^i) (q.val a)

variable {A} {p : A.Fiber ι x} {q : A.Fiber ι y} {r : A.Fiber ι z}

namespace DiskMatch

theorem unique {q' : A.Fiber ι y} (h : A.DiskMatch p q) (h' : A.DiskMatch p q') : q = q' :=
  Subtype.ext (Sol.ext fun a => (h a).unique (h' a))

theorem refl (p : A.Fiber ι x) : A.DiskMatch p p := by
  intro a
  simpa [coeff_taylor] using hasSum_single
    (f := fun i => coeff i (A.taylor p.val a) * (x-x)^i) 0 (fun i hi => by simp [hi])

theorem pull (h : A.DiskMatch p q) {B : Cover L} (f : B →ₐ[L.R] A) :
    B.DiskMatch (pullFiber f p) (pullFiber f q) := by
  intro a
  simpa only [coeff_taylor, hasse_hom, pullFiber_apply] using h (f a)

theorem coeff_shift [CharZero k] (h : A.DiskMatch p q) (a : A) (i : ℕ) :
    HasSum (fun j => j.choose i * (y-x)^(j-i) * coeff j (A.taylor p.val a))
      (coeff i (A.taylor q.val a)) := by
  simp only [coeff_taylor]
  let f := fun j : ℕ => j.choose i * (y-x)^(j-i) * p.val (A.hasse j a)
  have hf : HasSum (fun n => f (n+i)) (q.val (A.hasse i a)) := by
    simpa only [f, Nat.add_sub_cancel, coeff_taylor, hasse_hasse,
      map_mul, map_natCast, mul_right_comm] using h (A.hasse i a)
  have hz : ∑ j ∈ Finset.range i, f j = 0 := Finset.sum_eq_zero fun j hj => by
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  simpa only [hz, add_zero] using (hasSum_nat_add_iff i).mp hf

variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]

private theorem iff_of_le (h : A.DiskMatch p q) (hle : ‖z-y‖ ≤ ‖y-x‖) :
    A.DiskMatch q r ↔ A.DiskMatch p r := by
  unfold DiskMatch
  apply forall_congr'
  intro a
  simpa only [show y-x+(z-y)=z-x by abel] using
    hasSum_translate_iff hle (h.coeff_shift a) (r.val a)

theorem symm (h : A.DiskMatch p q) : A.DiskMatch q p :=
  (h.iff_of_le (norm_sub_rev x y).le).mpr (refl p)

theorem trans (h : A.DiskMatch p q) (h' : A.DiskMatch q r) : A.DiskMatch p r := by
  rcases le_total ‖z-y‖ ‖y-x‖ with hle | hle
  · exact (h.iff_of_le hle).mp h'
  · have : ‖x-y‖ ≤ ‖y-z‖ := by rw [norm_sub_rev x y, norm_sub_rev y z]; exact hle
    exact ((h'.symm.iff_of_le this).mp h.symm).symm

end DiskMatch

/-!
## Disk equivalences viewed in a valued overfield

Often the sheet sets already live over a smaller algebraically closed field
(e.g. qbar), and we want an equivalence at that level.
-/

variable {K : Type} [Field K] {ρ : k →+* K}

/-- An equivalence matching sheets by Taylor evaluation in a given valued overfield. -/
def IsDiskEquiv (A : Cover L) (σ : K →+* Ω) {x y : K}
    (e : A.Fiber ρ x ≃ A.Fiber ρ y) : Prop :=
  ∀ p, A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ (e p))

def DiskConnected (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x y : K) : Prop :=
  ∃ e : A.Fiber ρ x ≃ A.Fiber ρ y, A.IsDiskEquiv σ e

section

variable {σ : K →+* Ω} {x y z : K}
variable {e e' : A.Fiber ρ x ≃ A.Fiber ρ y}

namespace IsDiskEquiv

theorem iff (he : A.IsDiskEquiv σ e) {p : A.Fiber ρ x} {q : A.Fiber ρ y} :
    A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ q) ↔ e p = q :=
  ⟨fun h => A.injective_pushFiber σ ((he p).unique h), by rintro rfl; exact he p⟩

theorem unique (he : A.IsDiskEquiv σ e) (he' : A.IsDiskEquiv σ e') : e = e' :=
  Equiv.ext fun p => he.iff.mp (he' p)

theorem pull {B : Cover L} {eB : B.Fiber ρ x ≃ B.Fiber ρ y}
    (he : A.IsDiskEquiv σ e) (heB : B.IsDiskEquiv σ eB)
    (f : B →ₐ[L.R] A) (p : A.Fiber ρ x) :
    eB (pullFiber f p) = pullFiber f (e p) :=
  heB.iff.mp ((he p).pull f)

theorem refl (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x : K) :
    A.IsDiskEquiv σ (Equiv.refl (A.Fiber ρ x)) :=
  fun _ => DiskMatch.refl _

variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem symm (he : A.IsDiskEquiv σ e) : A.IsDiskEquiv σ e.symm := by
  intro q
  simpa using (he (e.symm q)).symm

theorem trans (he : A.IsDiskEquiv σ e) {e₂ : A.Fiber ρ y ≃ A.Fiber ρ z}
    (he₂ : A.IsDiskEquiv σ e₂) : A.IsDiskEquiv σ (e.trans e₂) :=
  fun p => (he p).trans (he₂ (e p))

end IsDiskEquiv

namespace DiskConnected

/-- Canonical disk identification of fibers. -/
def equiv (h : A.DiskConnected ρ σ x y) : A.Fiber ρ x ≃ A.Fiber ρ y :=
  h.choose

theorem isDiskEquiv (h : A.DiskConnected ρ σ x y) : A.IsDiskEquiv σ h.equiv :=
  h.choose_spec

theorem refl (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x : K) :
    A.DiskConnected ρ σ x x :=
  ⟨_, IsDiskEquiv.refl A ρ σ x⟩

theorem equiv_self (h : A.DiskConnected ρ σ x x) : h.equiv = .refl _ :=
  h.isDiskEquiv.unique (.refl A ρ σ x)

variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem symm (h : A.DiskConnected ρ σ x y) : A.DiskConnected ρ σ y x :=
  ⟨_, h.isDiskEquiv.symm⟩

theorem trans (h : A.DiskConnected ρ σ x y) (h' : A.DiskConnected ρ σ y z) :
    A.DiskConnected ρ σ x z :=
  ⟨_, h.isDiskEquiv.trans h'.isDiskEquiv⟩

theorem equiv_symm (h : A.DiskConnected ρ σ x y) :
    h.equiv.symm = h.symm.equiv :=
  h.isDiskEquiv.symm.unique h.symm.isDiskEquiv

theorem equiv_trans (h : A.DiskConnected ρ σ x y) (h' : A.DiskConnected ρ σ y z) :
    h.equiv.trans h'.equiv = (h.trans h').equiv :=
  (h.isDiskEquiv.trans h'.isDiskEquiv).unique (h.trans h').isDiskEquiv

end DiskConnected

end


/-- Matching descends along any map preserving constants and coordinate,
including when the base fields vary. -/
theorem DiskMatch.naturality {k' : Type} [Field k'] {L' : Line k'} {B : Cover L'} {ι' : k' →+* Ω}
    {p' : B.Fiber ι' x} {q' : B.Fiber ι' y} (h : B.DiskMatch p' q')
    (τ : k →+* k') (f : A →+* B)
    (hc : ∀ c, f (algebraMap k A c) = algebraMap k' B (τ c)) (ht : f A.t = B.t)
    (hp : ∀ a, p'.val (f a) = p.val a) (hq : ∀ a, q'.val (f a) = q.val a) :
    A.DiskMatch p q := by
  intro a
  simpa only [coeff_taylor, hasse_naturality A B τ f hc ht, hp, hq] using h (f a)

theorem DiskMatch.change {k' : Type} [Field k'] {L' : Line k'} {B : Cover L'} {ι' : k' →+* Ω}
    {p' : B.Fiber ι' x} {q' : B.Fiber ι' y} (h : B.DiskMatch p' q')
    {τ : k →+* k'} (f : Change τ A B) :
    A.DiskMatch (f.fiber ι' x p') (f.fiber ι' y q') :=
  h.naturality τ _ f.map_base f.map_t (fun _ => rfl) (fun _ => rfl)


/-- Disk splitting, unit-denominator case. No need to assume a model with good reduction.
The group-order input is simply expressed by the degree of a regular trivializing cover. -/
class DiskKit : Prop where
  connected {k : Type} [Field k] [CharZero k] {L : Line k}
      {K : Type} [Field K] [IsAlgClosed K]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
      [IsAlgClosed Ω] [CharZero Ω]
      {A : Cover L} {ρ : k →+* K} {T : Cover (L.map ρ)} {σ : K →+* Ω}
      (hs : (A.map ρ).SplitBy T) (hT : T.Regular) (hg : ‖(T.deg : Ω)‖ = 1)
      {x y : K} {R : ℝ} (h : ‖σ y - σ x‖ < R)
      (hd : ∀ z, ‖z - σ x‖ < R → L.d.eval₂ (σ.comp ρ) z ≠ 0) :
    A.DiskConnected ρ σ x y

end Curves.Cover
end OAI.NumberTheory.Transcendence

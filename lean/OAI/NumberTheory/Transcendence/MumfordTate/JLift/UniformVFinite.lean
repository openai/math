module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite presentation over valuation rings

A finite type algebra, torsion-free over the valuation ring, has finite
presentation. We prove finite generation of saturated ideals by
Dickson's lemma for leading residue monomials, keeping track also of
the box bounding monomial exponents.
-/

open MvPolynomial
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

namespace Presentation

variable {R ι : Type} [CommRing R]

lemma coinit {α : Type} [PartialOrder α] [WellQuasiOrderedLE α] (P : α → Prop) :
    ∃ s : Set α, s.Finite ∧ (∀ x ∈ s, P x) ∧ ∀ y, P y → ∃ x ∈ s, x ≤ y := by
  let s := {x | Minimal P x}
  have h : IsAntichain (· ≤ ·) s :=
    fun _ hx _ hy ne le => ne (le.antisymm (hy.2 hx.1 le))
  refine ⟨s, h.finite_of_wellQuasiOrdered wellQuasiOrdered_le, fun _ hx => hx.1, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := WellFoundedLT.exists_minimal inferInstance
    {x | P x ∧ x ≤ y} ⟨y, hy, le_rfl⟩
  exact ⟨x, ⟨hx.1.1, fun _ hz le => hx.2 ⟨hz, le.trans hx.1.2⟩ le⟩, hx.1.2⟩

local notation "M" => ι →₀ ℕ
local notation "Poly" => MvPolynomial ι R

def Box (d : M) (p : Poly) : Prop :=
  ∀ m, ¬ m ≤ d → p.coeff m = 0

variable [LinearOrder ι]

structure Pivot (d m : M) (p : Poly) : Prop where
  box : Box d p
  unit : IsUnit (p.coeff m)
  max : ∀ n, IsUnit (p.coeff n) → toLex n ≤ toLex m

variable [IsDomain R]
variable {d m : ι →₀ ℕ} {p : MvPolynomial ι R}

lemma Pivot.le (h : Pivot d m p) : m ≤ d :=
  by_contra fun ne => h.unit.ne_zero (h.box _ ne)

lemma Pivot.shift (h : Pivot d m p) (s : M) {e} (he : d+s ≤ e) :
    Pivot e (m+s) (p * monomial s 1) where
  box := by
    intro n hn
    rw [coeff_mul_monomial']
    split
    · rename_i le
      rw [mul_one, h.box]
      intro bad
      apply hn
      rw [← tsub_add_cancel_of_le le]
      exact (add_le_add_left bad _).trans he
    · rfl
  unit := by rw [coeff_mul_monomial, mul_one]; exact h.unit
  max n := by
    rw [coeff_mul_monomial']
    split
    · rename_i le
      rw [mul_one]
      intro hu
      rw [← tsub_add_cancel_of_le le]
      exact add_le_add_left (h.max _ hu) (toLex s)
    · intro h
      exact (h.ne_zero rfl).elim

def Leads (I : Ideal Poly) (d m : M) : Prop :=
  ∃ p ∈ I, Pivot d m p

def Covers (I J : Ideal Poly) : Prop :=
  ∀ d m, Leads I d m → Leads J d m

variable [Finite ι]

lemma finite (I : Ideal Poly) : ∃ J ≤ I, J.FG ∧ Covers I J := by
  obtain ⟨s, hf, hs, all⟩ := coinit (fun w : (M) × (M) => Leads I (w.1+w.2) w.1)
  choose p hp piv using fun w : s => hs w.1 w.2
  have := hf.fintype
  refine ⟨Ideal.span (Set.range p), Ideal.span_le.mpr (Set.range_subset_iff.mpr hp),
    Submodule.fg_span (Set.finite_range _), ?_⟩
  rintro d m h
  have le : m ≤ d := h.choose_spec.2.le
  obtain ⟨⟨n, t⟩, hw, hnt⟩ := all (m, d-m) (by simpa only [add_tsub_cancel_of_le le] using h)
  obtain ⟨k, rfl⟩ := exists_add_of_le (show n ≤ m from hnt.1)
  have ht : n+t+k ≤ d := by
    rw [add_right_comm]
    exact (add_le_add_right hnt.2 _).trans_eq (add_tsub_cancel_of_le le)
  exact ⟨_, Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self _)),
    (piv ⟨_, hw⟩).shift k ht⟩

def Saturated (I : Ideal Poly) : Prop :=
  ∀ (r : R) (_ : r ≠ 0) p, C r * p ∈ I → p ∈ I

variable [ValuationRing R]

omit [Finite ι] in
lemma zero_of_coeff {I : Ideal Poly} (sat : Saturated I) (hp : p ∈ I) (box : Box d p)
    (h : ∀ m, Leads I d m → p.coeff m = 0) : p = 0 := by
  by_contra ne
  obtain ⟨i, hi⟩ := p.support.exists_maximalFor (fun i => Ideal.span {p.coeff i})
    (support_nonempty.mpr ne)
  let r := p.coeff i
  have nr : r ≠ 0 := mem_support_iff.mp hi.1
  have dvd (n) : r ∣ p.coeff n := by
    by_cases e : p.coeff n = 0
    · rw [e]; exact dvd_zero _
    refine (ValuationRing.dvd_total _ _).elim id (fun d => ?_)
    exact Ideal.span_singleton_le_span_singleton.mp
      (hi.2 (mem_support_iff.mpr e) (Ideal.span_singleton_le_span_singleton.mpr d))
  obtain ⟨q, e⟩ := (C_dvd_iff_dvd_coeff r p).mpr dvd
  have iq : q.coeff i = 1 := mul_left_cancel₀ nr (by rw [mul_one, ← coeff_C_mul, ← e])
  have same (n) (hn : p.coeff n = 0) : q.coeff n = 0 :=
    (mul_eq_zero.mp (by rw [← coeff_C_mul, ← e, hn])).resolve_left nr
  let s := {n | IsUnit (q.coeff n)}
  have hf : s.Finite := q.support.finite_toSet.subset
    (fun _ hu => mem_support_iff.mpr (IsUnit.ne_zero hu))
  obtain ⟨n, hn, hm⟩ := Set.exists_max_image s toLex hf ⟨i, by simp [s, iq]⟩
  have piv : Leads I d n := ⟨q, sat r nr q (by rwa [← e]),
    fun m ne => same m (box m ne), hn, hm⟩
  exact IsUnit.ne_zero hn (same n (h n piv))

lemma solve {J : Type} [Fintype J] [LinearOrder J] (a : Matrix J J R)
    (diag : ∀ j, IsUnit (a j j)) (tri : ∀ i j, IsUnit (a i j) → i ≤ j) :
    Function.Surjective a.mulVec := by
  let k := IsLocalRing.residue R
  have ht : (k.mapMatrix a).BlockTriangular id := by
    intro i j h
    by_contra ne
    exact (tri i j ((isUnit_map_iff k _).mp (isUnit_iff_ne_zero.mpr ne))).not_gt h
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_, Matrix.mul_nonsing_inv _ ((isUnit_map_iff k _).mp ?_)⟩
  rw [k.map_det, Matrix.det_of_isUpperTriangular ht, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => ((diag i).map k).ne_zero)

omit [Finite ι] in
lemma covers_le {I J : Ideal Poly} (sat : Saturated I) (h : J ≤ I) (cv : Covers I J) :
    I ≤ J := by
  intro p hp
  let d := p.support.sup id
  have hb : Box d p := fun n ne => by_contra fun nz =>
    ne (Finset.le_sup (f := id) (mem_support_iff.mpr nz))
  let s := {m : Lex (M) | Leads I d (ofLex m)}
  have sf : s.Finite := ((Set.finite_Iic d).image toLex).subset
    (fun m hm => by
      obtain ⟨q, -, piv⟩ := hm
      exact ⟨_, piv.le, rfl⟩)
  have := sf.fintype
  let n (i : s) := ofLex i.val
  choose q hq piv using fun i : s => cv d _ i.2
  let a : Matrix s s R := .of (fun i j => (q j).coeff (n i))
  obtain ⟨x, hx⟩ := solve a (fun i => (piv i).unit)
    (fun i j => (piv j).max _) (fun i => p.coeff (n i))
  let g := ∑ i, q i * C (x i)
  have hg : g ∈ J := J.sum_mem (fun i _ => Ideal.mul_mem_right _ _ (hq i))
  have coeff_mul_C (p : Poly) (m) (r) : (p * C r).coeff m = p.coeff m * r := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  suffices p - g = 0 from (sub_eq_zero.mp this).symm ▸ hg
  refine zero_of_coeff (d := d) sat (sub_mem hp (h hg)) ?_ ?_
  · intro m ne
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hb m ne, sub_eq_zero, coeff_sum]
    exact Eq.symm (Finset.sum_eq_zero (fun i _ => by
      rw [coeff_mul_C, (piv i).box m ne, zero_mul]))
  · intro m hm
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero, g, coeff_sum, coeff_mul_C]
    exact (congrFun hx ⟨toLex m, hm⟩).symm

lemma fg (I : Ideal Poly) (sat : Saturated I) : I.FG := by
  obtain ⟨J, h, hj, cv⟩ := finite I
  rwa [← h.antisymm (covers_le sat h cv)]

end Presentation

public theorem finitePresentation {R A : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing A] (f : R →+* A) (h : f.FiniteType)
    (tf : ∀ r : R, r ≠ 0 → ∀ a, f r * a = 0 → a = 0) :
    f.FinitePresentation := by
  let := f.toAlgebra
  change Algebra.FiniteType R A at h
  change Algebra.FinitePresentation R A
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine ⟨n, g, hg, Presentation.fg _ ?_⟩
  intro r hr p hp
  change g (C r * p) = 0 at hp
  rw [map_mul, show g (C r) = f r from g.commutes r] at hp
  exact tf _ hr _ hp

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

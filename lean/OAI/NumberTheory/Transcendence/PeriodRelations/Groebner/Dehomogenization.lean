module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Orders
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Homogeneous

/-!
# Dehomogenizing a graded ideal in lifted order

All rows can be kept. For the canonical homogeneous ideal of projective
closure, in lifted graded order, this even preserves reducedness.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

universe u

variable {σ : Type u} {K : Type*} [Field K]

variable {a b : Option σ →₀ ℕ}

theorem some_inj (he : a.degree = b.degree) (hs : a.some = b.some) : a = b := by
  have han := degree_some a
  have hbn := degree_some b
  rw [hs] at han
  rw [← Finsupp.optionElim_some a, hs, show a none = b none by omega,
    Finsupp.optionElim_some]

/-- Compare total degree, then compare on the patch. -/
def lifted (m : MonOrd σ) : MonOrd (Option σ) :=
  keyOrder (B := Lex (ℕ × m.syn))
    { toFun := fun d => toLex (d.degree, m.toSyn d.some)
      map_zero' := by simp
      map_add' := by intros; simp; rfl }
    (by intro a b h
        have he := toLex.injective h
        exact some_inj (congrArg Prod.fst he) (m.toSyn.injective (congrArg Prod.snd he)))
    (fun d => Prod.Lex.toLex_mono (a := (0, 0)) ⟨Nat.zero_le _, m.zero_le _⟩)

variable {m : MonOrd σ}

theorem lifted_le :
    a ≼[lifted m] b ↔ a.degree < b.degree ∨ a.degree = b.degree ∧ a.some ≼[m] b.some :=
  Prod.Lex.toLex_le_toLex

theorem lifted_graded (m : MonOrd σ) : graded (lifted m) :=
  fun _ _ h => (lifted_le.mp h).elim le_of_lt (fun h => h.1.le)

theorem patch_pieces (d : ℕ) :
    (homogeneousSubmodule (Option σ) K d).map affinePatch.toLinearMap =
      restrictTotalDegree σ K d := by
  rw [affinePatch, map_homogeneous, ← productsLe_eq, ← map_restrict, aeval_X_left,
    AlgHom.toLinearMap_id, Submodule.map_id]

theorem patch_lift {p : MvPolynomial σ K} {d} (hp : p.totalDegree ≤ d) :
    ∃ q, IsHomogeneous q d ∧ affinePatch q = p := by
  exact (show p ∈ (homogeneousSubmodule (Option σ) K d).map affinePatch.toLinearMap from
    by rw [patch_pieces, mem_restrictTotalDegree]; exact hp)

theorem patch_surj :
    Function.Surjective (affinePatch (K := K) (σ := σ)) := by
  intro p; obtain ⟨q, -, he⟩ := patch_lift (p := p) le_rfl
  exact ⟨q, he⟩

theorem patch_monomial (a : Option σ →₀ ℕ) (c : K) :
    affinePatch (monomial a c) = monomial a.some c := by
  rw [affinePatch, aeval_mon, mpow_elim, one_pow, one_mul, ← aeval_mon, aeval_X_left];rfl

theorem some_degree_le (a : Option σ →₀ ℕ) : a.some.degree ≤ a.degree :=
  le_trans le_add_self (degree_some a).le

variable {p : MvPolynomial (Option σ) K} {d : ℕ}

theorem patch_support {e} (he : e ∈ (affinePatch p).support) :
    ∃ a ∈ p.support, a.some = e := by
  classical
  rw [p.as_sum, map_sum] at he
  obtain ⟨a, ha, he'⟩ := Finset.mem_biUnion.mp (support_sum he)
  rw [patch_monomial] at he'
  exact ⟨_, ha, (Finset.mem_singleton.mp (support_monomial_subset he')).symm⟩

theorem patch_totalDegree (p : MvPolynomial (Option σ) K) :
    (affinePatch p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le ?_
  intro e he
  obtain ⟨a, ha, rfl⟩ := patch_support he
  exact (some_degree_le a).trans (le_totalDegree ha)

theorem degree_of_hom {q : MvPolynomial σ K} {e}
    (hq : q.IsHomogeneous d) (he : e ∈ q.support) : e.degree = d :=
  (hq.degree_eq_sum_deg_support he).symm

theorem coeff_patch (hp : p.IsHomogeneous d) (ha : a ∈ p.support) :
    AddMonoidAlgebra.coeff (affinePatch p) a.some = AddMonoidAlgebra.coeff p a := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [patch_monomial, coeff_monomial, ite_eq_left rfl]
  · intro b hb hne
    rw [patch_monomial, coeff_monomial, ite_eq_right]
    exact fun he => hne (some_inj ((degree_of_hom hp hb).trans (degree_of_hom hp ha).symm) he)

theorem support_patch (hp : p.IsHomogeneous d) (ha : a ∈ p.support) :
    a.some ∈ (affinePatch p).support :=
  mem_support_iff.mpr (by rw [coeff_patch hp ha]; exact mem_support_iff.mp ha)

theorem degree_patch (m : MonOrd σ) (hp : p.IsHomogeneous d) :
    m.degree (affinePatch p) = ((lifted m).degree p).some := by
  by_cases hn : p = 0
  · simp [hn]
  have hh := (lifted m).degree_mem_support hn
  refine m.toSyn.injective (le_antisymm (deg_le_of_valid ?_)
    (m.le_degree (support_patch hp hh)))
  intro e he
  obtain ⟨a, ha, rfl⟩ := patch_support he
  exact (by simpa [lifted_le, degree_of_hom hp ha, degree_of_hom hp hh]
    using (lifted m).le_degree ha)

theorem leadingCoeff_patch (m : MonOrd σ) (hp : p.IsHomogeneous d) :
    m.leadingCoeff (affinePatch p) = (lifted m).leadingCoeff p := by
  by_cases hn : p = 0
  · simp [hn]
  rw [MonomialOrder.leadingCoeff, degree_patch m hp]
  exact coeff_patch hp ((lifted m).degree_mem_support hn)

variable {J : Ideal (MvPolynomial (Option σ) K)}

/-- Realign homogeneous components before restricting. -/
theorem patch_lift_mem (h : Homogeneous J)
    {z : MvPolynomial σ K} (hz : z ∈ J.map affinePatch) :
    ∃ q ∈ J, ∃ d, IsHomogeneous q d ∧ affinePatch q = z := by
  obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ patch_surj).mp hz
  let d := q.totalDegree
  refine ⟨∑ i ∈ Finset.range (d+1),
      X none ^ (d-i) * homogeneousComponent i q,
      J.sum_mem (fun i _ => J.mul_mem_left _ (h.component hq i)), d, ?_, ?_⟩
  · refine (homogeneousSubmodule _ _ d).sum_mem fun i hi => ?_
    rw [mem_homogeneousSubmodule]
    simpa [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)] using
      (isHomogeneous_X_pow none (d-i)).mul (homogeneousComponent_isHomogeneous i q)
  · rw [map_sum]
    have he : affinePatch (K := K) (σ := σ) (X none) = 1 := by simp [affinePatch]
    simp_rw [map_mul, map_pow, he, one_pow, one_mul]
    rw [← map_sum, sum_homogeneousComponent]

theorem patch_row (h : Homogeneous J) (ha : a ∈ initial (lifted m) J) :
    let r := affinePatch (row (lifted m) J a)
    r ∈ J.map affinePatch ∧ m.Monic r ∧ m.degree r = a.some := by
  refine ⟨Ideal.mem_map_of_mem _ (row_mem ..), ?_, ?_⟩
  · rw [MonomialOrder.Monic, leadingCoeff_patch m (h.row_hom ..)]
    exact row_monic ha
  · rw [degree_patch m (h.row_hom ..), degree_row ha]

theorem patch_initial (h : Homogeneous J) (ha : a ∈ initial (lifted m) J) :
    a.some ∈ initial m (J.map affinePatch) :=
  let hh := patch_row h ha
  ⟨_, hh.1, hh.2.1.ne_zero, hh.2.2⟩

theorem initial_patch_iff (h : Homogeneous J) {e} :
    e ∈ initial m (J.map affinePatch) ↔
      ∃ a ∈ initial (lifted m) J, a.some = e := by
  refine ⟨?_, by rintro ⟨a, ha, rfl⟩; exact patch_initial h ha⟩
  rintro ⟨p, hp, hn, rfl⟩
  obtain ⟨q, hq, d, hd, rfl⟩ := patch_lift_mem h hp
  exact ⟨_, degree_mem_initial hq (fun hz => hn (by rw [hz, map_zero])), (degree_patch m hd).symm⟩

theorem some_le (h : a ≤ b) : a.some ≤ b.some :=
  fun i => h (some i)

theorem lift_corner (h : Homogeneous J) {e} (he : e ∈ corners m (J.map affinePatch)) :
    ∃ a ∈ corners (lifted m) J, a.some = e := by
  obtain ⟨b, hb, rfl⟩ := (initial_patch_iff h).mp he.1
  obtain ⟨a, hab, ha⟩ := exists_corner hb
  exact ⟨_, ha, (Minimal.eq_of_ge he (patch_initial h ha.1) (some_le hab)).symm⟩

section
variable [Finite σ]

def patchGB (m : MonOrd σ) (J : Ideal (MvPolynomial (Option σ) K)) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (rgb (lifted m) J).image affinePatch

theorem mem_patchGB {r} :
    r ∈ patchGB m J ↔ ∃ a ∈ corners (lifted m) J, affinePatch (row (lifted m) J a) = r := by
  simp [patchGB, mem_rgb]

theorem isGB_patchGB (m : MonOrd σ) (h : Homogeneous J) :
    IsGB m (J.map affinePatch) (patchGB m J) where
  mem := by
    intro r hr; obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hr
    exact (patch_row h ha.1).1
  ne := by
    intro r hr; obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hr
    exact (patch_row h ha.1).2.1.ne_zero
  dvd := by
    intro e he
    obtain ⟨b, hbe, hb⟩ := exists_corner he
    obtain ⟨a, ha, rfl⟩ := lift_corner h hb
    exact ⟨_, mem_patchGB.mpr ⟨_, ha, rfl⟩, (patch_row h ha.1).2.2.trans_le hbe⟩

end

variable {A : Type*} [CommRing A] [Algebra K A] {x : σ → A}

/-- Homogeneous ideal of projective closure. -/
def closureIdeal (K : Type*) [Field K] [Algebra K A] (x : σ → A) :=
  hrel K (fun i : Option σ => i.elim 1 x)

theorem homogeneous_closureIdeal (K : Type*) [Field K] [Algebra K A] (x : σ → A) :
    Homogeneous (closureIdeal K x) := homogeneous_hrel K _

theorem mem_closureIdeal (hp : p.IsHomogeneous d) :
    p ∈ closureIdeal K x ↔ affinePatch p ∈ rel K x := by
  rw [closureIdeal, mem_hrel _ hp, mem_rel, aeval_affinePatch]

theorem patch_closureIdeal (K : Type*) [Field K] [Algebra K A] (x : σ → A) :
    (closureIdeal K x).map affinePatch = rel K x := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp, d, hd, rfl⟩ := patch_lift_mem (homogeneous_closureIdeal K x) hq
    exact (mem_closureIdeal hd).mp hp
  · intro hq
    obtain ⟨p, hp, rfl⟩ := patch_lift (p := q) le_rfl
    exact Ideal.mem_map_of_mem _ ((mem_closureIdeal hp).mpr hq)

theorem qhf_closureIdeal (K : Type*) [Field K] [Algebra K A] (x : σ → A) [Finite σ] :
    qhf (closureIdeal K x) = hilbert K x := by
  ext d
  rw [closureIdeal, qhf_hrel, hilbert, productsLe_eq]

theorem graded.closure_initial (hm : graded m) :
    a ∈ initial (lifted m) (closureIdeal K x) ↔ a.some ∈ initial m (rel K x) := by
  constructor
  · rw [← patch_closureIdeal K x]
    exact patch_initial (homogeneous_closureIdeal K x)
  rintro ⟨q, hq, hn, he⟩
  have hd : q.totalDegree ≤ a.degree := by
    rw [← hm.degree_eq, he]
    exact some_degree_le a
  obtain ⟨p, hp, rfl⟩ := patch_lift hd
  have hne : p ≠ 0 := fun hz => hn (by rw [hz, map_zero])
  exact ⟨p, (mem_closureIdeal hp).mpr hq, hne,
    some_inj (degree_of_hom hp ((lifted m).degree_mem_support hne))
      ((degree_patch m hp).symm.trans he)⟩

theorem graded.closure_corner (hm : graded m)
    (ha : a ∈ corners (lifted m) (closureIdeal K x)) :
    a.some ∈ corners m (rel K x) := by
  refine ⟨hm.closure_initial.mp ha.1, fun e he hle => ?_⟩
  have := ha.2 (y := e.optionElim 0) (hm.closure_initial.mpr (by simpa))
    (by
      intro i; cases i with
      | none => simp
      | some i => simpa using hle i)
  simpa using some_le this

theorem graded.patch_closure [Finite σ] (hm : graded m) :
    patchGB m (closureIdeal K x) = rgb m (rel K x) := by
  have h := homogeneous_closureIdeal K x
  refine isRGB_iff.mp ⟨by rw [← patch_closureIdeal]; exact isGB_patchGB m h, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hp
    rw [(patch_row h ha.1).2.2]
    exact hm.closure_corner ha
  · intro p hp; obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hp
    exact (patch_row h ha.1).2.1
  · intro p hp e he hn; obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hp
    rw [(patch_row h ha.1).2.2] at hn
    obtain ⟨b, hb, rfl⟩ := patch_support he
    exact fun hb' => row_tail hb (mt (congrArg Finsupp.some) hn) (hm.closure_initial.mpr hb')

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

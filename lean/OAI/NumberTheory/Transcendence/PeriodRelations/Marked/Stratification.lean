module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.RationalModel

/-!
# Stratification of affine parameter spaces

Used to get frames on finitely many algebraic strata, and in PT
arguments as a reduction to the generic point.

* A `Clip A` is a locally closed stratum of Spec A, presented by
  equations and one inequation.
* A `Stratification A` consists of finitely many such strata covering
  disjointly.
* `stratify`: generic criterion for finding a stratification with a
  desired property on each stratum. Criterion phrased using affine
  models (ModelQ), directed by inclusion: starting with any, it should
  suffice to factor through some larger one.

Only affine and field-valued behavior is needed here; no gluing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

structure Clip (A : Type) [CommRing A] where
  ideal : Ideal A
  d : A

namespace Clip

variable {A : Type} [CommRing A] (c : Clip A)

abbrev Q := A ⧸ c.ideal
abbrev elt : c.Q := Ideal.Quotient.mk _ c.d
abbrev R := Localization.Away c.elt

def incl : A →+* c.R :=
  (algebraMap c.Q c.R).comp (Ideal.Quotient.mk _)

variable {B : Type} [CommRing B]

lemma kernels : c.ideal ≤ RingHom.ker c.incl := by
  intro x hx
  rw [RingHom.mem_ker, incl, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

lemma unit : IsUnit (c.incl c.d) :=
  IsLocalization.Away.algebraMap_isUnit c.elt

lemma unique {t t' : c.R →+* B} (h : t.comp c.incl = t'.comp c.incl) : t = t' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers c.elt)
  refine RingHom.ext fun x => ?_
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h y

variable {K : Type} [Field K]

def Holds (t : A →+* K) : Prop := c.ideal ≤ RingHom.ker t ∧ t c.d ≠ 0

lemma holds (t : c.R →+* K) : c.Holds (t.comp c.incl) := by
  refine ⟨?_,(c.unit.map t).ne_zero⟩
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (c.kernels hx), map_zero]

lemma lift {t : A →+* K} (h : c.Holds t) :
    ∃ t' : c.R →+* K, t'.comp c.incl = t := by
  let u := Ideal.Quotient.lift c.ideal t (fun _ hx => RingHom.mem_ker.mp (h.1 hx))
  have hu (x : A) : u (Ideal.Quotient.mk c.ideal x) = t x := Ideal.Quotient.lift_mk ..
  have he : IsUnit (u c.elt) := by unfold elt; rw [hu]; exact isUnit_iff_ne_zero.mpr h.2
  exact ⟨IsLocalization.Away.lift c.elt he,
    RingHom.ext fun x => (IsLocalization.Away.lift_eq c.elt he _).trans (hu x)⟩

abbrev base [Algebra ℚ A] [Algebra.FiniteType ℚ A] : BaseQ :=
  BaseQ.of c.R

/-- Integral nonempty locally closed subscheme. -/
def Good : Prop := c.ideal.IsPrime ∧ c.d ∉ c.ideal

end Clip

structure Stratification (A : Type) [CommRing A] where
  parts : Finset (Clip A)
  good : ∀ c ∈ parts, c.Good
  cover {K : Type} [Field K] (t : A →+* K) :
    ∃ c ∈ parts, c.Holds t
  disjoint {K : Type} [Field K] (t : A →+* K)
    {c c'} (hc : c ∈ parts) (hc' : c' ∈ parts) :
    c.Holds t → c'.Holds t → c = c'

variable {A : Type} [CommRing A] {K : Type} [Field K]

lemma Stratification.bijective (s : Stratification A) :
    Function.Bijective (fun p : Σ c : s.parts, c.val.R →+* K =>
      p.2.comp p.1.val.incl) := by
  constructor
  · rintro ⟨⟨c,hc⟩,u⟩ ⟨⟨c',hc'⟩,u'⟩ h
    change u.comp c.incl = u'.comp c'.incl at h
    obtain rfl := s.disjoint _ hc hc' (c.holds u) (h.symm ▸ c'.holds u')
    obtain rfl := c.unique h
    rfl
  · intro t
    obtain ⟨c,hc,h⟩ := s.cover t
    obtain ⟨u,rfl⟩ := c.lift h
    exact ⟨⟨⟨c,hc⟩,u⟩, rfl⟩

namespace Clip

private def Done (P : Clip A → Prop) (c : Clip A) : Prop :=
  ∃ s : Finset (Clip A), (∀ j ∈ s, j.Good ∧ P j) ∧
  ∀ {K : Type} [Field K] (t : A →+* K),
    (c.Holds t ↔ ∃ j ∈ s, j.Holds t) ∧
    (∀ j ∈ s, ∀ j' ∈ s, j.Holds t → j'.Holds t → j = j')

private lemma union {P : Clip A → Prop} (c u v : Clip A) (hu : Done P u) (hv : Done P v)
    (h : ∀ {K : Type} [Field K] (t : A →+* K),
      (c.Holds t ↔ u.Holds t ∨ v.Holds t) ∧ (u.Holds t → v.Holds t → False)) :
    Done P c := by
  classical
  obtain ⟨s,gs,hs⟩ := hu
  obtain ⟨w,gw,hw⟩ := hv
  refine ⟨s ∪ w, ?_, ?_⟩
  · intro j hj
    exact (Finset.mem_union.mp hj).elim (gs _) (gw _)
  intro K _ t
  rw [(h t).1,(hs t).1,(hw t).1]
  constructor
  · simp only [Finset.mem_union, or_and_right, exists_or]
  intro j hj j' hj' ej ej'
  obtain hj | hj := Finset.mem_union.mp hj <;>
    obtain hj' | hj' := Finset.mem_union.mp hj'
  · exact (hs t).2 j hj j' hj' ej ej'
  · exact ((h t).2 ((hs t).1.mpr ⟨_,hj,ej⟩) ((hw t).1.mpr ⟨_,hj',ej'⟩)).elim
  · exact ((h t).2 ((hs t).1.mpr ⟨_,hj',ej'⟩) ((hw t).1.mpr ⟨_,hj,ej⟩)).elim
  · exact (hw t).2 j hj j' hj' ej ej'

private lemma larger (I : Ideal A) (x : A) (hx : x ∉ I) :
    I < I ⊔ Ideal.span {x} :=
  lt_of_le_not_ge le_sup_left fun he => hx (he ((le_sup_right (a := I) (b := Ideal.span {x})) (Ideal.subset_span rfl)))

private theorem done [IsNoetherianRing A] {P : Clip A → Prop}
    (h : ∀ (I : Ideal A) (a : A), I.IsPrime → a ∉ I →
      ∃ d ∉ I, P ⟨I,a*d⟩)
    (I : Ideal A) (a : A) : Done P ⟨I,a⟩ := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal A)) generalizing a with
  | h I ih =>
  by_cases ha : a ∈ I
  · refine ⟨∅,by simp, ?_⟩
    intro K _ t
    have hn : ¬ Holds ⟨I,a⟩ t := fun h => h.2 (RingHom.mem_ker.mp (h.1 ha))
    simp [hn]
  by_cases hp : I.IsPrime
  · obtain ⟨d,hd,p⟩ := h I a hp ha
    have good : Good ⟨I,a*d⟩ := ⟨hp,fun hx => (hp.2 hx).elim ha hd⟩
    refine union _ ⟨I,a*d⟩ _ ?_ (ih _ (larger I d hd) a) ?_
    · exact ⟨{⟨I,a*d⟩},by simp [good,p], by simp⟩
    intro K _ t
    simp only [Holds, map_mul, mul_ne_zero_iff, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    tauto
  · have itop : I ≠ ⊤ := by rintro rfl; exact ha trivial
    rw [Ideal.isPrime_iff, and_iff_right itop] at hp
    push Not at hp
    obtain ⟨x,y,hxy,hx,hy⟩ := hp
    refine union _ _ _ (ih _ (larger I x hx) a) (ih _ (larger I y hy) (a*x)) ?_
    intro K _ t
    have hd (e : I ≤ RingHom.ker t) : t x = 0 ∨ t y = 0 := by
      simpa only [RingHom.mem_ker,map_mul,mul_eq_zero] using e hxy
    simp only [Holds, map_mul, mul_ne_zero_iff, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    tauto

end Clip

/-- Generic stratification criterion. For any map to an affine model introduce
an enlargement; conclude the desired property for strata factoring through it. -/
theorem stratify [Algebra ℚ A] [Algebra.FiniteType ℚ A] (P : Clip A → Prop)
    (h : ∀ {k : Type} [Field k] [CharZero k]
      (M : ModelQ k) (f : A →+* M),
      ∃ (N : ModelQ k) (e : M ≤ N),
        ∀ (c : Clip A) (g : N →+* c.R),
          g.comp ((ModelQ.into e).comp f) = c.incl → P c) :
    ∃ s : Stratification A, ∀ c ∈ s.parts, P c := by
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  suffices localCase : ∀ (I : Ideal A) (a : A), I.IsPrime → a ∉ I →
      ∃ d ∉ I, P ⟨I,a*d⟩ by
    obtain ⟨s,hs,hn⟩ := Clip.done localCase ⊥ 1
    exact ⟨⟨s,fun c hc => (hs c hc).1,
      fun t => (hn t).1.mp ⟨bot_le,show t 1 ≠ 0 by simp⟩,
      fun t _ _ hc hc' => (hn t).2 _ hc _ hc'⟩,
      fun c hc => (hs c hc).2⟩
  intro I a hp _
  let R := A ⧸ I
  let q : A →+* R := Ideal.Quotient.mk I
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℚ R).injective
  let k := FractionRing R
  obtain ⟨M,f,hf⟩ := ModelQ.exists_of_fraction (k := k) R

  obtain ⟨N,e,he⟩ := h M (f.comp q)
  obtain ⟨d, hd, g, hg⟩ := N.factor_loc ((ModelQ.into e).comp f) hf
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective d
  subst d
  refine ⟨b, fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_⟩
  let c : Clip A := ⟨I,a*b⟩
  have unit : IsUnit ((algebraMap R c.R) (q b)) := by
    have := c.unit
    change IsUnit (c.incl (a*b)) at this
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_right this
  let φ : Localization.Away (q b) →+* c.R :=
    IsLocalization.Away.lift _ unit
  apply he c (φ.comp g)
  refine RingHom.ext fun x => ?_
  exact (congrArg φ (DFunLike.congr_fun hg (q x))).trans
    (IsLocalization.Away.lift_eq _ unit (q x))

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked

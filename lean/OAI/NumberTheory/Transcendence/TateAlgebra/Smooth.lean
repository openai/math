module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Subdomains
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.NilpotentKer

/-!
# Tests on smooth dagger affinoids

For these test algebras we have scalar detection, stable under
passage to subdomains. We need only a convenient nilpotent
lifting criterion here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology
open Flavor

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {s : Flavor} {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {ι : Type} [Finite ι]

section

private lemma normed_aff {R : Type} [NormedCommRing R] [NormOneClass R]
    [NormedAlgebra K R] [FiniteDimensional K R] [IsUltrametricDist R] :
    Aff s K R := by
  have : CompleteSpace R := FiniteDimensional.complete K R
  let b := Module.finBasis K R
  choose c hc using fun i => NormedField.exists_lt_norm K ‖b i‖
  have pos i := (norm_nonneg _).trans_lt (hc i)
  have h i : ‖(c i)⁻¹ • b i‖ ≤ (1 : Radius) := by
    change _ ≤ (1 : ℝ)
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (pos i),mul_one]
    exact (hc i).le
  refine Aff.of_ball ((T.eval h).comp s.incl) fun x => ⟨∑ i, b.repr x i • c i • s.X i, ?_⟩
  have nz i := norm_pos_iff.mp (pos i)
  simp [nz]

variable [FiniteDimensional K A]

private lemma of_embedding {S : Type} [NormedRing S] [NormOneClass S] [NormedAlgebra K S]
    (f : A →ₐ[K] S) (hf : Function.Injective f)
    (u : ∀ x y : S, ‖x+y‖ ≤ max ‖x‖ ‖y‖) :
    Aff s K A := by
  let := NormedCommRing.induced A S f hf
  let : NormedAlgebra K A := NormedAlgebra.induced K A S f
  have : NormOneClass A := ⟨by change ‖f 1‖ = 1; simp⟩
  have : IsUltrametricDist A := ⟨fun x y z => by
    simp only [dist_eq_norm]
    change ‖f _‖ ≤ _
    rw [← sub_add_sub_cancel x y z,map_add]; exact u _ _⟩
  exact normed_aff

private lemma of_equiv {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    [IsUltrametricDist E] [Nontrivial A] (e : A ≃ₗ[K] E) :
    Aff s K A := by
  have := Module.Finite.equiv e
  have : Nontrivial E := e.injective.nontrivial
  let Tm : Module.End K E →ₐ[K] (E →L[K] E) :=
    AlgHom.ofLinearMap LinearMap.toContinuousLinearMap.toLinearMap rfl (fun _ _ => rfl)
  have inj : Function.Injective Tm := LinearMap.toContinuousLinearMap.injective
  refine of_embedding (Tm.comp ((e.conjAlgEquiv K).toAlgHom.comp (Algebra.lmul K A)))
    (inj.comp ((e.conjAlgEquiv K).injective.comp Algebra.lmul_injective))
    (fun x y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_)
  refine (IsUltrametricDist.norm_add_le_max (x z) (y z)).trans (max_le ?_ ?_)
  · exact (x.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · exact (y.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

lemma Aff.of_finite : Aff s K A := by
  cases subsingleton_or_nontrivial A
  · exact (normed_aff (R := K)).of_surjective (Algebra.ofId K A) (fun _ => ⟨0, Subsingleton.elim ..⟩)
  exact of_equiv (Module.finBasis K A).equivFun

end

structure Clean (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing A] [Algebra K A] : Prop where
  aff : Aff dagger K A
  lift {C D : Type} [CommRing C] [CommRing D] [Algebra K C] [Algebra K D]
    [FiniteDimensional K C] [FiniteDimensional K D]
    (p : C →ₐ[K] D) : Function.Surjective p → IsNilpotent (RingHom.ker p) →
      ∀ f : A →ₐ[K] D, ∃ g : A →ₐ[K] C, p.comp g = f

variable {C D : Type} [CommRing C] [CommRing D] [Algebra K C] [Algebra K D]
variable {Ω : Type} [Field Ω] [Algebra K Ω]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma point_surj {p : C →ₐ[K] D} (hp : Function.Surjective p)
    (hn : IsNilpotent (RingHom.ker p)) (x : C →ₐ[K] Ω) : ∃ y : D →ₐ[K] Ω, y.comp p = x := by
  refine ⟨_,p.liftOfSurjective_comp hp x (fun a ha => ?_)⟩
  obtain ⟨n,hn⟩ := hn
  have hz : a ^ n = 0 := hn.le (Ideal.pow_mem_pow ha n)
  exact show x a = 0 from IsNilpotent.eq_zero ⟨n, by rw [← map_pow,hz,map_zero]⟩

lemma Clean.domain (a : Clean K A)
    {f : A →ₐ[K] B} {D : Set (A →ₐ[K] Ω)} (d : DomainRep dagger f D) :
    Clean K B where
  aff := d.target
  lift p hp hn g := by
    obtain ⟨l,hl⟩ := a.lift p hp hn (g.comp f)
    obtain ⟨q,hq,_⟩ := d.lift .of_finite l fun x => by
      obtain ⟨y,rfl⟩ := point_surj hp hn x
      rw [AlgHom.comp_assoc,hl]; exact d.maps (y.comp g)
    exact ⟨q,d.cancel .of_finite _ _ (by rw [AlgHom.comp_assoc,hq,hl])⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma shrink {p : C →ₐ[K] D} (hn : IsNilpotent (RingHom.ker p))
    (i : A →ₐ[K] C) (hi : Function.Injective i) (j : B →ₐ[K] D) (q : A →ₐ[K] B)
    (e : p.comp i = j.comp q)
    (hq : Function.Surjective q) [FiniteDimensional K B] [IsNoetherianRing A] :
    FiniteDimensional K A ∧ IsNilpotent (RingHom.ker q) := by
  obtain ⟨n,hn⟩ := hn
  have hz : RingHom.ker q ^ n = ⊥ := by
    rw [← Ideal.map_eq_bot_iff_of_injective hi, Ideal.map_pow]
    refine bot_unique ((Ideal.pow_right_mono ?_ _).trans hn.le)
    rw [Ideal.map_le_iff_le_comap]
    change _ ≤ RingHom.ker (p.comp i)
    rw [e]
    exact fun x hx => (congrArg j (RingHom.mem_ker.mp hx)).trans (map_zero j)
  exact ⟨Module.finite_of_surjective_of_ker_le_nilradical q hq
    (fun _ h => mem_nilradical.mpr ⟨_,hz.le (Ideal.pow_mem_pow h n)⟩)
    (IsNoetherian.noetherian _), _, hz⟩

omit [CompleteSpace K] in
private lemma lift_finite (a : Clean K A)
    {p : C →ₐ[K] D} (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p))
    (f : A →ₐ[K] D) [FiniteDimensional K f.range] :
    ∃ g : A →ₐ[K] C, p.comp g = f := by
  obtain ⟨ι,_,w,hw⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial' (R := K) (S := f.range)).mp inferInstance
  choose y hy using fun i => hp (w (MvPolynomial.X i))
  let u := MvPolynomial.aeval (R := K) y
  have e : p.comp u = f.range.val.comp w := MvPolynomial.algHom_ext (by simpa [u])
  let q := (p.comp u.range.val).codRestrict f.range (by
    rintro ⟨_,b,rfl⟩
    change (p.comp u) b ∈ _
    rw [e]
    exact (w b).property)
  have hq : Function.Surjective q := fun x => by
    obtain ⟨b,rfl⟩ := hw x
    exact ⟨u.rangeRestrict b, Subtype.ext (DFunLike.congr_fun e b)⟩
  have := isNoetherianRing_of_surjective _ _ u.rangeRestrict.toRingHom u.rangeRestrict_surjective
  obtain ⟨_,k⟩ := shrink hn u.range.val Subtype.val_injective f.range.val q rfl hq
  obtain ⟨g,hg⟩ := a.lift q hq k f.rangeRestrict
  exact ⟨u.range.val.comp g, congrArg f.range.val.comp hg⟩

variable [Algebra.IsAlgebraic K Ω]

private lemma lift_small (a : Clean K A)
    (ε : D →ₐ[K] Ω) (he : IsNilpotent (RingHom.ker ε))
    {p : C →ₐ[K] D} (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p))
    (f : A →ₐ[K] D) :
    ∃ g : A →ₐ[K] C, p.comp g = f := by
  have ar := a.aff.of_surjective _ f.rangeRestrict_surjective
  let q := ε.comp f.range.val
  have := ar.noetherian
  have := ar.finite_range q
  have := (shrink he f.range.val Subtype.val_injective q.range.val _ rfl q.rangeRestrict_surjective).1
  exact lift_finite a hp hn f

open scoped TensorProduct
open Algebra.TensorProduct

private lemma over (a : Clean K A) : Lifts Ω (Ω ⊗[K] A) := by
  intro C _ _ ε he D _ _ p hp hn f
  let := Algebra.compHom C (algebraMap K Ω)
  let := Algebra.compHom D (algebraMap K Ω)
  have : IsScalarTower K Ω C := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K Ω D := .of_algebraMap_eq fun _ => rfl
  obtain ⟨g,hg⟩ := lift_small a (ε.restrictScalars K) he (p := p.restrictScalars K) hp hn
    ((f.restrictScalars K).comp includeRight)
  refine ⟨lift (Algebra.ofId _ _) g (fun _ _ => .all ..),?_⟩
  ext
  rw [← hg]; simp

private lemma vanish_finite {Ω A B : Type} [Field Ω] [IsAlgClosed Ω]
    [CommRing A] [CommRing B] [Algebra Ω A] [Algebra Ω B] [FiniteDimensional Ω B]
    (a : Lifts Ω A) (f : A →ₐ[Ω] B) {x : A} (hx : IsNilpotent x) :
    f x = 0 := by
  have := IsNoetherianRing.of_finite Ω B
  by_contra h
  let ann := LinearMap.ker (LinearMap.mulRight B (f x))
  have proper : ann ≠ ⊤ := by
    intro e
    have : 1 ∈ ann := e.symm ▸ Submodule.mem_top
    exact h (by simpa [ann] using this)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal ann proper
  let := Ideal.Quotient.field m
  let ε : B ⧸ m →ₐ[Ω] Ω := IsAlgClosed.lift
  have mem (n : ℕ) : f x ∈ m ^ n := by
    by_cases hn : n = 0
    · simp [hn]
    let q := ε.comp (Ideal.Quotient.factorₐ Ω (Ideal.pow_le_self (I := m) hn))
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine a.vanishes q ⟨n,?_⟩ ((Ideal.Quotient.mkₐ Ω _).comp f) hx
    have k : RingHom.ker q ≤ m.map (Ideal.Quotient.mk (m^n)) := by
      intro y hy
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp
        (ε.injective (by rw [map_zero]; exact hy)))
    exact bot_unique ((Ideal.pow_right_mono k n).trans (by rw [← Ideal.map_pow, Ideal.map_quotient_self]))
  obtain ⟨⟨r,hr⟩,he⟩ := (m.mem_iInf_smul_pow_eq_bot_iff (f x)).mp (by simpa using mem)
  have e : 1 - r ∈ ann := by
    change r * f x = f x at he
    simp [ann, sub_mul, he]
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem (le e) hr))

variable [IsAlgClosed Ω]

include Ω in
lemma Clean.reduced (a : Clean K A) : IsReduced A := by
  constructor
  intro x hx
  refine a.aff.detect fun f l => congrArg l (includeRight_injective (algebraMap K Ω).injective ?_)
  have := vanish_finite (over a) (Algebra.TensorProduct.map (.id Ω Ω) f) (hx.map includeRight)
  simpa using this

lemma Aff.jacobson (a : Aff dagger K A) : IsJacobsonRing A := by
  obtain ⟨I,_,p,hp⟩ := a
  exact isJacobsonRing_of_surjective (R := W I K) ⟨p.toRingHom,hp⟩

lemma Clean.detect (a : Clean K A) {x y : A}
    (h : ∀ z : A →ₐ[K] Ω, z x = z y) :
    x = y := by
  have := a.reduced (Ω := Ω)
  have := a.aff.jacobson
  rw [← sub_eq_zero, ← Ideal.mem_bot,
      ← Ideal.isRadical_bot.radical, Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  obtain ⟨z,rfl⟩ := a.aff.exists_ker (Ω := Ω) m hm.2
  rw [RingHom.mem_ker, map_sub, h, sub_self]

end OAI.NumberTheory.Transcendence.TateAlgebra

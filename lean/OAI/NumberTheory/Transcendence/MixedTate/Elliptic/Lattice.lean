module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper

/-!
# Period ratios, j and isogenies

Uniformization of an elliptic variety gives, for some τ, a standard lattice
chart `Std`. We use this to characterize isogenies etc. The last step
for classification (arithmetic of j and existence over the algebraic
numbers) will use explicit cubics.
-/

open UpperHalfPlane AlgebraicGeometry CategoryTheory Module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open AGp

/-- An identification of the lattice with the standard lattice
of periods τ and 1. -/
structure Std {S : Scheme} (A : AGp S) (q : S.pt ℂ) (τ : ℍ) where
  e : ℂ ≃ₗ[ℂ] A.Lie q
  mem (z : ℂ) : e z ∈ A.lattice q ↔ z ∈ lat τ

namespace Std

variable {τ τ' : ℍ}

section

variable {S T : Scheme} {A : AGp S} {B : AGp T} {q : S.pt ℂ} {r : T.pt ℂ}
variable (p : Std A q τ)

lemma e_one_ne : p.e 1 ≠ 0 := p.e.map_ne_zero_iff.mpr one_ne_zero

lemma e_eq (z : ℂ) : p.e z = z • p.e 1 := by rw [← map_smul, smul_eq_mul, mul_one]

lemma horiz : p.e 1 ∈ A.lattice q := (p.mem _).mpr (one_lat τ)
lemma vert : p.e τ ∈ A.lattice q := (p.mem _).mpr (tau_mem τ)

lemma per_iff (w : A.Lie q) :
    w ∈ A.lattice q ↔ ∃ m n : ℤ, w = (m + n * (τ : ℂ)) • p.e 1 := by
  obtain ⟨z,rfl⟩ := p.e.surjective w
  rw [p.mem, mem_lat, exists_comm]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [← p.e_eq, p.e.injective.eq_iff, eq_comm, add_comm]

lemma symm_mem (w : A.Lie q) : p.e.symm w ∈ lat τ ↔ w ∈ A.lattice q := by
  rw [← p.mem, LinearEquiv.apply_symm_apply]

lemma memQ (z : ℂ) :
    p.e z ∈ A.latticeQ q ↔ ∃ a b : ℚ, z = a * τ + b := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := mem_latticeQ.mp h
    rw [← map_nsmul, p.mem, mem_lat, nsmul_eq_mul] at he
    obtain ⟨a,b,h⟩ := he
    refine ⟨a/n,b/n,?_⟩
    push_cast
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    linear_combination -h
  · rintro ⟨a,b,rfl⟩
    rw [show (a : ℂ)*τ + b = a • (τ : ℂ) + b • (1 : ℂ) by simp [Rat.smul_def]]
    rw [map_add, map_rat_smul, map_rat_smul]
    exact add_mem (Submodule.smul_mem _ _ (lattice_le_latticeQ p.vert))
      (Submodule.smul_mem _ _ (lattice_le_latticeQ p.horiz))

lemma mapsQ (f : A.Lie q →ₗ[ℂ] B.Lie r)
    (h1 : f (p.e 1) ∈ B.latticeQ r) (ht : f (p.e τ) ∈ B.latticeQ r) :
    ∀ v ∈ A.latticeQ q, f v ∈ B.latticeQ r := by
  intro v hv
  obtain ⟨z,rfl⟩ := p.e.surjective v
  obtain ⟨a,b,rfl⟩ := (p.memQ _).mp hv
  rw [show (a : ℂ)*τ + b = a • (τ : ℂ) + b • (1 : ℂ) by simp [Rat.smul_def]]
  simp only [map_add, map_rat_smul]
  exact add_mem (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ h1)

def transfer (l : A.Lie q ≃ₗ[ℂ] B.Lie r) (hl : ∀ v, l v ∈ B.lattice r ↔ v ∈ A.lattice q) :
    Std B r τ where
  e := p.e.trans l
  mem z := (hl _).trans (p.mem z)

include p

lemma same_j (p' : Std A q τ') : j τ = j τ' := by
  let a := p'.e.symm (p.e 1)
  rw [j_pairJ, j_pairJ, pairJ_eq]
  refine ⟨a, p'.e.symm.map_ne_zero_iff.mpr p.e_one_ne, fun z => ?_⟩
  rw [mul_comm, show z * a = p'.e.symm (p.e z) by rw [p.e_eq, map_smul]; rfl]
  exact (p'.symm_mem _).trans (p.mem z)

lemma switch (he : j τ' = j τ) : Nonempty (Std A q τ') := by
  rw [j_pairJ, j_pairJ, pairJ_eq] at he
  obtain ⟨a,ha,h⟩ := he
  exact ⟨(LinearEquiv.smulOfNeZero ℂ ℂ a ha).trans p.e,
    fun z => (p.mem _).trans (h z)⟩

omit p

def of_pair (L : PeriodPair) (e : ℂ ≃ₗ[ℂ] A.Lie q)
    (he : ∀ z, e z ∈ A.lattice q ↔ z ∈ L.lattice)
    {a} (s : LatticeScale (stdPair τ) L a) : Std A q τ where
  e := (LinearEquiv.smulOfNeZero ℂ ℂ a s.1).trans e
  mem z := (he _).trans (s.mem z)


variable [ExpTheory]

lemma exists_std (hA : A.AbVar) (hd : finrank ℂ (A.Lie q) = 1) :
    ∃ τ, Nonempty (Std A q τ) := by
  let b : Basis (Fin 2) ℤ (A.lattice q) := finBasisOfFinrankEq ℤ _
    (by rw [hA.finrank_lattice, hd, mul_one])
  let e : A.Lie q ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let L : PeriodPair := ⟨e (b 0), e (b 1), by
    have h := (independent_basis_lattice b).map' (e.restrictScalars ℝ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (e.restrictScalars ℝ).injective)
    convert! h using 1
    funext i; fin_cases i <;> rfl⟩
  obtain ⟨τ,a,s⟩ := exists_scale_std L
  refine ⟨τ,⟨of_pair L e.symm ?_ s⟩⟩
  intro z
  rw [PeriodPair.mem_lattice]
  change _ ↔ ∃ m n : ℤ, (m : ℂ) * e (b 0) + n * e (b 1) = z
  simp_rw [← zsmul_eq_mul, ← map_zsmul, ← map_add, ← LinearEquiv.eq_symm_apply]
  constructor
  · intro hv
    have h := congrArg Subtype.val (b.sum_repr ⟨_,hv⟩)
    rw [Fin.sum_univ_two] at h
    exact ⟨_,_,h⟩
  · rintro ⟨m,n,h⟩
    rw [← h]
    exact add_mem (zsmul_mem (b 0).prop _) (zsmul_mem (b 1).prop _)

def transferIso {B : AGp S} (i : A ≅ B) : Std B q τ :=
  p.transfer (dEquiv i q) (d_mem_lattice_iff i.hom (ptEquiv i q).injective)

end

section

variable [ExpTheory] [HomTheory] {k : Type} [Field k] [IsAlgClosed k]
variable {A B : AGp (Sp k)} {q : (Sp k).pt ℂ}
variable (p : Std A q τ)

lemma exists_iso (hA : A.AbVar) (hB : B.AbVar) (p' : Std B q τ) :
    ∃ i : A ≅ B, ∀ z, i.hom.d q (p.e z) = p'.e z := by
  obtain ⟨i,hi⟩ := HomTheory.fullIso hA hB (p.e.symm.trans p'.e)
    (fun v => (p'.mem _).trans (p.symm_mem v))
  exact ⟨i,by simp [hi]⟩

include p in
lemma iso_iff (hA : A.AbVar) (hB : B.AbVar) (p' : Std B q τ') :
    j τ = j τ' ↔ Nonempty (A ≅ B) := by
  constructor
  · intro h
    obtain ⟨p''⟩ := p'.switch h
    obtain ⟨i,_⟩ := p.exists_iso hA hB p''
    exact ⟨i⟩
  · rintro ⟨i⟩
    exact (p.transferIso i).same_j p'

end

end Std

variable {A B : AGp (Sp qbar)} {τ τ' : ℍ}

lemma Std.ratio (p : Std A fiber τ) : PeriodRatio A τ :=
  ⟨_,p.e_one_ne,p.per_iff⟩

namespace EllipticCurve

lemma finrank (ha : EllipticCurve A) : Module.finrank ℂ (A.Lie fiber) = 1 :=
  (A.finrank_lie_eq fiber).trans ha.2

lemma exists_v (ha : EllipticCurve A) (v : A.Lie fiber) (hv : v ≠ 0) :
    ∃ e : ℂ ≃ₗ[ℂ] A.Lie fiber, ∀ z, e z = z • v := by
  let f : ℂ →ₗ[ℂ] A.Lie fiber := LinearMap.toSpanSingleton _ _ v
  have hi : Function.Injective f := smul_left_injective ℂ hv
  exact ⟨LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [ha.finrank,finrank_self])).mp hi⟩, fun _ => rfl⟩

lemma std (ha : EllipticCurve A) (h : PeriodRatio A τ) : Nonempty (Std A fiber τ) := by
  obtain ⟨v,hv,h⟩ := h
  obtain ⟨e,he⟩ := ha.exists_v v hv
  refine ⟨e,fun z => ?_⟩
  rw [h, mem_lat, exists_comm]
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [← he, e.injective.eq_iff, eq_comm, add_comm]


variable [ExpTheory]

lemma period (ha : EllipticCurve A) : ∃ τ, PeriodRatio A τ :=
  let ⟨τ,⟨p⟩⟩ := Std.exists_std ha.1 ha.finrank
  ⟨τ,p.ratio⟩

lemma std_j (ha : EllipticCurve A) : j τ = jInvariant A ↔ Nonempty (Std A fiber τ) :=
  let ⟨p⟩ := ha.std (Classical.epsilon_spec ha.period)
  ⟨fun h => p.switch h, fun ⟨p'⟩ => p'.same_j p⟩

lemma agrees (ha : EllipticCurve A) (τ : ℍ) : j τ = jInvariant A ↔ PeriodRatio A τ :=
  ha.std_j.trans ⟨fun ⟨p⟩ => p.ratio, ha.std⟩

lemma iso [HomTheory] (ha : EllipticCurve A) (hb : EllipticCurve B) :
    jInvariant A = jInvariant B ↔ Nonempty (A ≅ B) :=
  let ⟨p⟩ := ha.std (Classical.epsilon_spec ha.period)
  let ⟨p'⟩ := hb.std (Classical.epsilon_spec hb.period)
  p.iso_iff ha.1 hb.1 p'

end EllipticCurve

lemma upper_ne (τ : ℍ) {c d : ℚ} (h : c ≠ 0 ∨ d ≠ 0) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro e
  have a : c = 0 ∧ d = 0 := indep_rat τ (by simpa)
  exact h.elim (· a.1) (· a.2)

namespace Std

variable [ExpTheory] (p : Std A fiber τ) (p' : Std B fiber τ')

lemma hom_ext (ha : EllipticCurve A) {f g : A ⟶ B}
    (h : f.d fiber (p.e 1) = g.d fiber (p.e 1)) : f = g := by
  apply ha.1.d_injective fiber
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := p.e.surjective v
  rw [p.e_eq,map_smul,map_smul,h]

lemma fraction_of_hom (ha : EllipticCurve A) (f : A ⟶ B) (hne : f ≠ 0) :
    ∃ a b c d : ℤ,
      f.d fiber (p.e 1) = p'.e (c * τ' + d) ∧
      (c ≠ 0 ∨ d ≠ 0) ∧
      (a : ℂ) * τ' + b = (c * τ' + d) * τ := by
  obtain ⟨c,d,h₁⟩ := mem_lat.mp ((p'.symm_mem _).mpr (d_lattice f _ p.horiz))
  obtain ⟨a,b,hτ⟩ := mem_lat.mp ((p'.symm_mem _).mpr (d_lattice f _ p.vert))
  refine ⟨a,b,c,d,(p'.e.eq_symm_apply.mp h₁).symm,?_,?_⟩
  · contrapose! hne
    refine p.hom_ext ha (p'.e.symm.injective ?_)
    rw [← h₁]
    simp [hne]
  · rw [hτ,h₁,p.e_eq τ,map_smul,map_smul,smul_eq_mul,mul_comm]

lemma exists_hom [HomTheory] (ha : EllipticCurve A) (hb : EllipticCurve B)
    {a b c d : ℚ} (h : c ≠ 0 ∨ d ≠ 0)
    (e : (a : ℂ) * τ' + b = ((c : ℂ) * τ' + d) * τ) :
    ∃ f : A ⟶ B, f ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
      f.d fiber (p.e 1) = p'.e (n * (c * τ' + d)) := by
  let r : ℂ := c * τ' + d
  let l := p'.e.toLinearMap ∘ₗ (r • p.e.symm.toLinearMap)
  have hl (z) : l (p.e z) = p'.e (r * z) := by simp [l]
  have h₁ : l (p.e 1) ∈ B.latticeQ fiber := by
    rw [hl,mul_one,p'.memQ]
    exact ⟨c,d,rfl⟩
  have hτ : l (p.e τ) ∈ B.latticeQ fiber := by
    rw [hl,p'.memQ]
    exact ⟨a,b,e.symm⟩
  obtain ⟨n,hn,f,hf⟩ := HomTheory.fullQ ha.1 hb.1 l (p.mapsQ l h₁ hτ)
  have hf1 : f.d fiber (p.e 1) = p'.e (n * r) := by
    rw [hf, LinearMap.smul_apply, hl, mul_one, ← map_nsmul, nsmul_eq_mul]
  refine ⟨f,?_,n,hn,hf1⟩
  rintro rfl
  have : p'.e (n * r) ≠ 0 :=
    p'.e.map_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (upper_ne τ' h))
  exact this (by rw [← hf1]; simp)

end Std

section Family

variable [ExpTheory] {ι : Type} {A : ι → AGp (Sp qbar)}
variable (ha : ∀ i, EllipticCurve (A i))

include ha

lemma independent_if {τ : ι → ℍ} (he : ∀ i, j (τ i) = jInvariant (A i))
    (h : NoFractionalRelations τ) : Independent A := by
  let p (i) := ((ha i).std_j.mp (he i)).some
  have rel {i k} (f : A i ⟶ A k) (hf : f ≠ 0) :
      k = i ∧ ∃ d : ℤ, f.d fiber ((p i).e 1) = (p k).e d := by
    obtain ⟨a,b,c,d,hf1,hcd,e⟩ := (p i).fraction_of_hom (p k) (ha i) f hf
    obtain ⟨he,_,hc,_⟩ := h k i a b c d (by exact_mod_cast hcd) (by simpa)
    have : c = 0 := by exact_mod_cast hc
    exact ⟨he,d,by simp [hf1,this]⟩
  refine ⟨ha,?_,fun i k hik ⟨f,hf⟩ => hik (rel f hf).1.symm⟩
  intro i f
  by_cases hf : f = 0
  · exact ⟨0,by simp [hf]⟩
  obtain ⟨_,d,hd⟩ := rel f hf
  refine ⟨d,(p i).hom_ext (ha i) ?_⟩
  rw [hd,d_intCast, LinearMap.smul_apply,LinearMap.id_apply, ← map_zsmul, zsmul_eq_mul,mul_one]

lemma independent_iff [HomTheory] (τ : ι → ℍ) (he : ∀ i, j (τ i) = jInvariant (A i)) :
    Independent A ↔ NoFractionalRelations τ := by
  refine ⟨?_, independent_if ha he⟩
  intro hi k i a b c d hcd e
  let p (i) := ((ha i).std_j.mp (he i)).some
  obtain ⟨f,hf,n,hn,hf1⟩ := (p i).exists_hom (p k) (ha i) (ha k) hcd e
  have : i = k := by_contra fun h => hi.2.2 h ⟨f,hf⟩
  subst k
  obtain ⟨m,hm⟩ := hi.2.1 i f
  rw [hm,d_intCast,LinearMap.smul_apply,LinearMap.id_apply,
    ← map_zsmul,(p i).e.injective.eq_iff,zsmul_eq_mul,mul_one] at hf1
  have h : n * c = 0 ∧ n * d = m := indep_rat (τ i) (by push_cast; rw [hf1]; ring)
  have hc : c = 0 := (mul_eq_zero.mp h.1).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  have h : a = d ∧ b = 0 := indep_rat (τ i) (by simpa [hc] using e)
  exact ⟨rfl,h.2,hc,h.1⟩

end Family

open Polynomial in
lemma quadratic_iff (τ : ℍ) : (minpoly ℚ (τ : ℂ)).natDegree = 2 ↔
    ¬ NoFractionalRelations (fun _ : Unit => τ) := by
  constructor
  · intro h hi
    let p := minpoly ℚ (τ : ℂ)
    have hc : p.coeff 2 ≠ 0 := by rw [← h]; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [h]; decide))
    have he : (p.coeff 2 : ℂ) * (τ : ℂ)^2 + (p.coeff 1 : ℂ) * τ + p.coeff 0 = 0 := by
      have ee : (aeval (τ : ℂ)) p = 0 := minpoly.aeval ..
      rw [p.as_sum_range_C_mul_X_pow,h] at ee
      simp [Finset.sum_range_succ] at ee
      linear_combination ee
    exact hc (hi () () (-(p.coeff 1)) (-(p.coeff 0)) (p.coeff 2) 0 (.inl hc) (by
      push_cast; linear_combination -he)).2.2.1
  · intro h
    unfold NoFractionalRelations at h
    push Not at h
    obtain ⟨_,_,a,b,c,d,_,e,h⟩ := h
    have hc : c ≠ 0 := by
      rintro rfl
      have : a = d ∧ b = 0 := indep_rat τ (by simpa using e)
      exact h rfl this.2 rfl this.1
    let p := C c * X ^ 2 + C (d-a) * X + C (-b)
    have hd : p.natDegree = 2 := natDegree_quadratic hc
    have hp : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [hd]; decide)
    have he : (aeval (τ : ℂ)) p = 0 := by simp [p]; linear_combination -e
    have hi : IsAlgebraic ℚ (τ : ℂ) := ⟨p,hp,he⟩
    have lo := minpoly.natDegree_pos hi.isIntegral
    have up := natDegree_le_of_dvd (minpoly.dvd _ _ he) hp
    have : (minpoly ℚ (τ : ℂ)).natDegree ≠ 1 := by
      rw [Ne,minpoly.natDegree_eq_one_iff]
      rintro ⟨q,hq⟩
      exact τ.im_ne_zero (show (τ : ℂ).im = 0 by rw [← hq]; simp)
    omega

lemma cm_iff [ExpTheory] [HomTheory] (ha : EllipticCurve A) (hp : PeriodRatio A τ) :
    ¬ NonCM A ↔ (minpoly ℚ (τ : ℂ)).natDegree = 2 := by
  rw [quadratic_iff,
    ← independent_iff (fun _ => ha) (fun _ : Unit => τ)
      (fun _ => (ha.agrees τ).mpr hp)]
  exact not_congr ⟨fun h => ⟨fun _ => ha, fun _ => h, fun _ _ h => (h rfl).elim⟩,
    fun h => h.2.1 ()⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

module

public import OAI.NumberTheory.Transcendence.Modularity.Def.WildGeneric

/-!
# Slice: classifying exceptional points

In the absence of a good multiplier, there is a nonzero equivariant
functional sl → ω over an algebraically closed extension. Depending
on incidence of the corresponding plane with the nilpotent cone,
we get, in a suitable frame, either
1. upper triangular shape with prescribed diagonal ratio, or
2. monomial shape.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Def.Wild

open IsLocalRing Function Filter Matrix
open Arith Arith.Local Arith.LocalCoh LocalEP


variable {p : Nat.Primes} {B : CNL (k p)} {L : Type} [Field L]

section

variable [Algebra (k p) L] (u : GR (G p) B)

private lemma det_kills (m : Matrix (Fin 3) (Fin 3) B)
    (h : ∀ i, pack B (m i) ∈ relations p (ad p u)) :
    Kills u m.det := by
  intro x
  obtain ⟨y,rfl⟩ := (pack B).surjective x
  have e : y ᵥ* m.adjugate ᵥ* m = m.det • y := by
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  rw [← map_smul, ← e, vecMul_eq_sum (v := _ ᵥ* _), map_sum]
  exact Submodule.sum_mem _ (fun i _ => by rw [map_smul]; exact relations_smul p u _ (h i))

private lemma functional (f : B →ₐ[k p] L)
    (bad : ¬ ∃ d : B, d ≠ 0 ∧ Kills u d) :
    ∃ l : sl L →ₗ[L] L, l ≠ 0 ∧ ∀ g x, l (ad p (u.map f.toRingHom) g x) =
      algebraMap (k p) L (cycRed p g).val * l x := by
  let v : relations p (ad p u) → (Fin 3 → L) :=
    fun x => f ∘ (pack B).symm x.val
  have h : Submodule.span L (Set.range v) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    obtain ⟨ι,a,-,ha,hli⟩ := exists_linearIndependent' L v
    let e : Fin 3 ≃ ι := (Pi.basisFun L (Fin 3)).indexEquiv
      (Module.Basis.mk hli (ha.trans he).ge)
    let m := Matrix.of (fun i => (pack B).symm (a (e i)).val)
    refine bad ⟨m.det, ?_, det_kills u _ (by
      intro i
      have he : pack B (m i) = (a (e i)).val := LinearEquiv.apply_symm_apply ..
      rw [he]; exact (a (e i)).property)⟩
    have : IsUnit (m.map f) := linearIndependent_rows_iff_isUnit.mp
      (hli.comp e e.injective)
    intro hz
    have := ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
    exact this (show (m.map f).det = 0 from (f.map_det m).symm.trans (by rw [hz, map_zero]))
  obtain ⟨r,nz,hr⟩ := Submodule.exists_le_ker_of_lt_top _ h
  let l := r.comp (pack L).symm.toLinearMap
  have ann (x : sl B) (hx : x ∈ relations p (ad p u)) : l (mapSl f x) = 0 := by
    obtain ⟨y,rfl⟩ := (pack B).surjective x
    rw [mapSl_pack]
    simpa [v, l] using LinearMap.mem_ker.mp (hr (Submodule.subset_span
      (Set.mem_range_self (f := v) (⟨_,hx⟩))))
  refine ⟨l, fun e => nz (LinearMap.ext fun y => ?_), fun g x => ?_⟩
  · simpa [l] using DFunLike.congr_fun e (pack L y)
  have eval (y) : l (ad p (u.map f.toRingHom) g (mapSl f y)) =
      algebraMap (k p) L (cycRed p g).val * l (mapSl f y) := by
    have h0 := ann _ (Submodule.subset_span ⟨g,y,rfl⟩)
    rwa [map_sub, mapSl_ad, map_smul, map_sub, l.map_smul_of_tower, sub_eq_zero, Algebra.smul_def] at h0
  obtain ⟨z,rfl⟩ := (pack L).surjective x
  have decomp : pack L z = ∑ i, z i • mapSl f (pack B (Pi.single i 1)) := by
    simp_rw [mapSl_pack, ← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Pi.single_apply, apply_ite f]
  rw [decomp, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ad_smul, map_smul, eval, map_smul]
  simp only [smul_eq_mul]
  ring

end

def framed (v : GR (G p) L) (P : GL₂ L) : GR (G p) L :=
  (MulAut.conj (P⁻¹)).toMonoidHom.comp v

lemma framed_apply (v : GR (G p) L) (P : GL₂ L) (g) :
    framed v P g = P⁻¹ * v g * P := by simp [framed]

lemma framed_det (v : GR (G p) L) (P : GL₂ L) (g) :
    (framed v P g).det.val = (v g).det.val := by
  rw [framed_apply, map_mul, map_mul, map_inv, mul_comm _ (v g).det]
  simp

def Defined (S : Subfield L) (m : GL₂ L) : Prop :=
  ∀ i j, m i j ∈ S

lemma Defined.mul {S : Subfield L} {m n : GL₂ L} (h : Defined S m) (t : Defined S n) :
    Defined S (m*n) := by
  intro i j
  rw [Units.val_mul, mul_apply]
  exact S.sum_mem fun _ _ => S.mul_mem (h ..) (t ..)

lemma Defined.one (S : Subfield L) : Defined S 1 := by
  intro i j
  simp [one_apply]
  split <;> simp

lemma Defined.inv {S : Subfield L} {m : GL₂ L} (h : Defined S m) : Defined S m⁻¹ := by
  have d : m.val.det ∈ S := by
    rw [det_fin_two]
    exact S.sub_mem (S.mul_mem (h ..) (h ..)) (S.mul_mem (h ..) (h ..))
  intro i j
  have e : m⁻¹.val = m.val.det⁻¹ • m.val.adjugate := by
    simp [Matrix.inv_def]
  rw [e, adjugate_fin_two]
  refine S.mul_mem (S.inv_mem d) ?_
  fin_cases i <;> fin_cases j <;> simp [h _ _]

private def binary (a b c : L) (x : Fin 2 → L) :=
  a*x 0^2 + b*x 0*x 1 + c*x 1^2

private def nilp (x : Fin 2 → L) : sl L :=
  pack L ![-x 0*x 1, x 0^2, -(x 1^2)]

private lemma nilp_conjugate [Algebra (k p) L] (v : GR (G p) L) (g) (x) :
    nilp ((v g).val *ᵥ x) = (v g).det.val • ad p v g (nilp x) := by
  apply Subtype.ext
  change _ = (v g).val.det • (ad p v g (nilp x)).val
  rw [ad_apply]
  suffices h : (nilp ((v g).val *ᵥ x)).val * (v g).val =
      (v g).val.det • ((v g).val * (nilp x).val) from by
    simpa [mul_assoc] using congrArg (· * (v g)⁻¹.val) h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilp, pack, mulVec, dotProduct, mul_apply, det_fin_two] <;> ring

private lemma nilp_form (l : sl L →ₗ[L] L) (hl : l ≠ 0) :
    ∃ a b c : L, ¬(a=0 ∧ b=0 ∧ c=0) ∧ ∀ x, l (nilp x) = binary a b c x := by
  let t (i : Fin 3) := l (pack L (Pi.single i 1))
  have eval (x) :
      l (pack L x) = x 0 * t 0 + x 1 * t 1 + x 2 * t 2 := by
    conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : L) by ext; simp [Pi.single_apply]]
    simp [t, Fin.sum_univ_succ, add_assoc]
  refine ⟨t 1,-t 0,-t 2,fun ⟨h,r,s⟩ => hl (LinearMap.ext fun x => ?_), fun x => ?_⟩
  · obtain ⟨y,rfl⟩ := (pack L).surjective x
    simp [eval, h, neg_eq_zero.mp r, neg_eq_zero.mp s]
  · simp [nilp, binary, eval]
    ring

open Polynomial in
private lemma quadratic_root [IsAlgClosed L] (a b c : L) (hc : c ≠ 0) :
    ∃ t, a + b*t + c*t^2 = 0 := by
  let q := C a + C b*X + C c*X^2
  have h : q.coeff 2 ≠ 0 := by simp [q, hc]
  obtain ⟨t,e⟩ := IsAlgClosed.exists_root q (by
    have := le_degree_of_ne_zero h
    exact ne_of_gt (lt_of_lt_of_le (by decide) this))
  exact ⟨t, by simpa [q, IsRoot] using e⟩

private lemma first_frame [IsAlgClosed L] (a b c : L) (h : ¬ (a=0 ∧ b=0 ∧ c=0)) :
    ∃ (t : L) (P : GL₂ L) (r s : L), (∀ S : Subfield L, t ∈ S → Defined S P) ∧ ¬ (r=0 ∧ s=0) ∧
      ∀ x, binary a b c (P.val *ᵥ x) = binary 0 r s x := by
  by_cases hc : c = 0
  · let m := !![(0:L),1;1,0]
    refine ⟨0,GeneralLinearGroup.mkOfDetNeZero m (by simp [m]),b,a,?_,by tauto,fun x => ?_⟩
    · intro S _ i j
      change m i j ∈ S
      fin_cases i <;> fin_cases j <;> simp [m]
    · change binary _ _ _ (m *ᵥ x) = _
      simp [binary, hc, mulVec, dotProduct, m]
      ring
  · obtain ⟨t,ht⟩ := quadratic_root a b c hc
    let m := !![1,0;t,1]
    refine ⟨t,GeneralLinearGroup.mkOfDetNeZero m (by simp [m]),b+2*c*t,c,?_,by tauto,fun x => ?_⟩
    · intro S h i j
      change m i j ∈ S
      fin_cases i <;> fin_cases j <;> simp [m, h]
    · change binary _ _ _ (m *ᵥ x) = _
      simp [binary, mulVec, dotProduct, m]
      linear_combination (x 0)^2 * ht

def Single (m : GL₂ L) : Prop :=
  m 1 0 = 0 ∧ (m 1 1)^2 = m.det.val^2

def Diagonal (m : GL₂ L) : Prop :=
  m 0 1 = 0 ∧ m 1 0 = 0

def OffDiagonal (m : GL₂ L) : Prop :=
  m 0 0 = 0 ∧ m 1 1 = 0

lemma cross_ne (m : GL₂ L) : m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0 := by
  rw [← det_fin_two]
  exact m.det.ne_zero

private def covariant (m : GL₂ L) (q : (Fin 2 → L) → L) : Prop :=
  ∀ x, q (m.val *ᵥ x) = m.det.val^2 * q x

private lemma single_of {c : L} (hc : c ≠ 0) {m : GL₂ L}
    (h : covariant m (binary 0 0 c)) : Single m := by
  have a := h ![1,0]
  have b := h ![0,1]
  simp [binary, mulVec, dotProduct, hc] at a b
  exact ⟨a, mul_left_cancel₀ hc (b.trans (mul_comm ..))⟩

private lemma mono_of {c : L} (hc : c ≠ 0) {m : GL₂ L}
    (h : covariant m (binary 0 c 0)) : Diagonal m ∨ OffDiagonal m := by
  have a := h ![1,0]
  have b := h ![0,1]
  simp [binary, mulVec, dotProduct, hc] at a b
  unfold Diagonal OffDiagonal
  have := cross_ne m
  rcases a with a|a <;> rcases b with b|b <;> simp [a,b] at this ⊢

private lemma covariant_framed {v : GR (G p) L} {g} {q q' : (Fin 2 → L) → L}
    (h : covariant (v g) q) (P : GL₂ L) (he : ∀ x, q (P.val *ᵥ x) = q' x) :
    covariant (framed v P g) q' := by
  intro x
  rw [← he, ← he, framed_det, ← h, mulVec_mulVec, mulVec_mulVec, framed_apply]
  simp [← mul_assoc]

def Classified (v : GR (G p) L) : Prop :=
  (∃ (t : L) (P : GL₂ L), (∀ S : Subfield L, t ∈ S → Defined S P) ∧
    ∀ g, Single (framed v P g)) ∨
  (∃ (t s : L) (P : GL₂ L), (∀ S : Subfield L, t ∈ S → s ∈ S → Defined S P) ∧
    ∀ g, Diagonal (framed v P g) ∨ OffDiagonal (framed v P g))

private lemma classify_binary [IsAlgClosed L] (v : GR (G p) L)
    (a b c : L) (ne : ¬(a=0 ∧ b=0 ∧ c=0)) (h : ∀ g, covariant (v g) (binary a b c)) :
    Classified v := by
  obtain ⟨t,P,r,s,hP,hn,he⟩ := first_frame a b c ne
  by_cases hr : r = 0
  · subst r
    exact Or.inl ⟨t,P,hP,fun g => single_of (fun e => hn ⟨rfl,e⟩) (covariant_framed (h g) P he)⟩
  · let z := -s/r
    have e : r*z = -s := by dsimp [z]; field_simp
    let m := !![1,z;0,1]
    let Q := GeneralLinearGroup.mkOfDetNeZero m (by simp [m])
    refine Or.inr ⟨t,z,P*Q,fun S ht hz => (hP S ht).mul ?_, fun g => mono_of hr ?_⟩
    · intro i j
      change m i j ∈ S
      fin_cases i <;> fin_cases j <;> simp [m, hz]
    · apply covariant_framed (h g)
      intro x
      rw [Units.val_mul, ← mulVec_mulVec, he]
      change binary _ _ _ (m *ᵥ x) = _
      simp [binary, mulVec, dotProduct, m]
      linear_combination (x 1)^2 * e

variable [Algebra (k p) L] {ρ : Residual p} {u : GR (G p) B}

def Determinant (v : GR (G p) L) : Prop :=
  ∀ g, (v g).det.val = algebraMap (k p) L (cycRed p g).val

lemma determinant_map (h : Slice ρ u) (f : B →ₐ[k p] L) :
    Determinant (u.map f.toRingHom) := by
  intro g
  rw [GR.map, MonoidHom.comp_apply, GeneralLinearGroup.map_det]
  change f (u g).det.val = _
  rw [h.det, f.commutes]

lemma Determinant.framed {v : GR (G p) L} (h : Determinant v) (P) :
    Determinant (framed v P) := fun g => (framed_det ..).trans (h g)

lemma classify [IsAlgClosed L] (h : Slice ρ u)
    (bad : ¬ ∃ d : B, d ≠ 0 ∧ Kills u d)
    (f : B →ₐ[k p] L) :
    Classified (u.map f.toRingHom) := by
  obtain ⟨l,hl,e⟩ := functional u f bad
  obtain ⟨a,b,c,hn,q⟩ := nilp_form l hl
  refine classify_binary _ a b c hn fun g x => ?_
  rw [← q, nilp_conjugate, map_smul, e, q, determinant_map h f g, smul_eq_mul, ← mul_assoc, sq]

/-- Enough continuity on frame entries to read off cocycles and closed loci. -/
def Separated (v : GR (G p) L) : Prop :=
  ∀ i j, ∀ x : L, x ≠ 0 →
    ∃ φ : Module.Dual (k p) L, φ x ≠ 0 ∧ Continuous (fun g => φ (v g i j))

lemma Separated.closed {v : GR (G p) L} (h : Separated v) (i j) (x : L) :
    IsClosed {g | v g i j = x} := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  by_contra hn
  obtain ⟨φ,hφ,hc⟩ := h i j _ (sub_ne_zero.mpr hn)
  apply hφ
  rw [map_sub, sub_eq_zero]
  exact closure_minimal (fun _ e => congrArg φ e) (isClosed_eq hc continuous_const) hg

private lemma notin_power {R X : Type} [CommRing R] [IsLocalRing R] [AddCommGroup X]
    [Module R X] (N : Submodule R X) [Module.Finite R N] (x : X) (hx : x ≠ 0)
    [IsNoetherianRing R] : ∃ n : ℕ, x ∉ maximalIdeal R ^ n • N := by
  by_contra! h
  let y : N := ⟨x, by simpa using h 0⟩
  suffices y = 0 from hx (congrArg Subtype.val this)
  change y ∈ (⊥ : Submodule R N)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal R)
    (Ideal.IsMaximal.ne_top inferInstance), Submodule.mem_iInf]
  intro n
  have : x ∈ (maximalIdeal R ^ n • (⊤ : Submodule R N)).map N.subtype := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    exact h n
  obtain ⟨w,hw,e⟩ := this
  rwa [← show w = y from Subtype.ext e]

private lemma separating {ι : Type} [Finite ι] [Algebra B L] [IsScalarTower (k p) B L]
    (z : ι → L) (x : L) (hx : x ≠ 0) :
    ∃ φ : Module.Dual (k p) L, φ x ≠ 0 ∧ ∀ i, Continuous (fun b : B => φ (b • z i)) := by
  let N := Submodule.span B (insert x (Set.range z))
  have : Module.Finite B N :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span ((Set.finite_range z).insert x))
  obtain ⟨n,h⟩ := notin_power N x hx
  change x ∉ (maximalIdeal B ^ n • N).restrictScalars (k p) at h
  obtain ⟨φ,hφ,hh⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨φ,hφ,fun i => ?_⟩
  let f : B →+ k p :=
    { toFun := fun b => φ (b • z i)
      map_zero' := by simp
      map_add' := by simp [add_smul] }
  apply continuous_of_continuousAt_zero f
  apply tendsto_nhds_of_eventually_eq
  rw [map_zero]
  filter_upwards [(CNL.isAdic B).hasBasis_nhds_zero.mem_of_mem (i := n) trivial] with b hb
  have : z i ∈ N := Submodule.subset_span (Or.inr ⟨i,rfl⟩)
  change b • z i ∈ φ.ker
  apply hh
  exact Submodule.smul_mem_smul (I := maximalIdeal B ^ n) hb this

lemma separated_framed (h : Slice ρ u) (f : B →ₐ[k p] L) (P : GL₂ L) :
    Separated (framed (u.map f.toRingHom) P) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower (k p) B L := IsScalarTower.of_algebraMap_eq (fun _ => (f.commutes _).symm)
  intro i j x hx
  let z (t : Fin 2 × Fin 2) := P⁻¹.val i t.1 * P t.2 j
  obtain ⟨φ,hφ,hc⟩ := separating (B := B) z x hx
  refine ⟨φ,hφ,?_⟩
  have cont : Continuous (fun g => ∑ b, ∑ a, φ (u g a b • z (a,b))) := by
    refine continuous_finsetSum _ (fun b _ => continuous_finsetSum _ (fun a _ => ?_))
    exact (hc (a,b)).comp
      (show Continuous fun g => u g a b from by have := h.cont; fun_prop)
  apply cont.congr
  intro g
  rw [framed_apply]
  simp only [Units.val_mul, mul_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => congrArg φ ?_
  change f (u g a b) * (P⁻¹.val i a * P b j) = _ * f (u g a b) * _
  ring

end OAI.NumberTheory.Transcendence.Modularity.Def.Wild

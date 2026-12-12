module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.IdealSpec
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-! # Determinant ideals

Vanishing on a product of fixed-determinant loci iff membership in the
ideal. By evaluating over a reduced algebra (scale a column on GL).
-/

open MvPolynomial Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

namespace Det

noncomputable section

variable {k ι n : Type} [Field k] [Fintype n] [DecidableEq n]

local notation "P" => MvPolynomial (ι × n × n) k

def x (i : ι) : Matrix n n P := of fun a b => X (i,a,b)
def rel (d : ι → k) (i : ι) : P := (x i).det - C (d i)

variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {d : ι → k}

def value (g : P →ₐ[k] A) (i) := g.mapMatrix (x i)

lemma kill (g : P →ₐ[k] A) :
    Ideal.span (Set.range (rel d)) ≤ RingHom.ker g ↔
    ∀ i, (value g i).det = algebraMap k A (d i) := by
  simp only [Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, rel, value, map_sub, AlgHom.map_det, sub_eq_zero,
    show ∀ c, g (C c) = algebraMap k A c from g.commutes]

def ev (y : ι → Matrix n n A) : P →ₐ[k] A :=
  aeval fun t => y t.1 t.2.1 t.2.2

lemma value_ev (y : ι → Matrix n n A) : value (ev (k := k) y) = y := by
  ext i a b
  exact aeval_X _ (i,a,b)

lemma ev_value (g : P →ₐ[k] A) : ev (value g) = g :=
  algHom_ext fun t => aeval_X _ t

lemma scale (m : n)
    (f : P →ₐ[k] A) (hf : ∀ i, IsUnit (value f i).det) (b : A →ₐ[k] B)
    (hb : ∀ i, b (value f i).det = algebraMap k B (d i)) :
    ∃ g : P →ₐ[k] A, Ideal.span (Set.range (rel d)) ≤ RingHom.ker g ∧
      b.comp g = b.comp f := by
  choose t ht using show ∀ i, ∃ x, algebraMap k A (d i) = (value f i).det * x from
    fun i => (hf i).dvd
  have one (i) : b (t i) = 1 := by
    apply ((hf i).map b).mul_left_cancel
    rw [← map_mul, ← ht,b.commutes,mul_one,hb]
  let v i a := if a = m then t i else 1
  refine ⟨ev fun i => of fun r s => v i s * value f i r s, ?_,?_⟩
  · rw [kill,value_ev]
    intro i
    rw [det_mul_row, show ∏ s, v i s = t i by simp [v], mul_comm, ← ht]
  · apply algHom_ext
    rintro ⟨i,r,s⟩
    rw [AlgHom.comp_apply,ev,aeval_X]
    change b (v i s * _) = _
    rw [map_mul, show b (v i s) = 1 by simp [v,apply_ite b,one],one_mul]
    rfl

lemma detect [Fintype ι] [Algebra k ℂ] (m : n) (hd : ∀ i, d i ≠ 0)
    (p : P) (h : ∀ g : P →ₐ[k] ℂ, Ideal.span (Set.range (rel d)) ≤ RingHom.ker g → g p = 0)
    (q : P →ₐ[k] B) (hq : Ideal.span (Set.range (rel d)) ≤ RingHom.ker q) :
    q p = 0 := by
  let D : P := ∏ i : ι, (x i).det
  have qx (i) : q (x i).det = algebraMap k B (d i) := by
    rw [AlgHom.map_det]
    exact (kill q).mp hq i
  have unit : IsUnit (q D) := by
    rw [map_prod, IsUnit.prod_iff]
    intro i _
    rw [qx]
    exact (isUnit_iff_ne_zero.mpr (hd i)).map _
  let f : P →ₐ[k] Localization.Away D := IsScalarTower.toAlgHom ..
  let b : Localization.Away D →ₐ[k] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers D) (f := q) (by
      intro y
      obtain ⟨j, hj⟩ := y.property
      change IsUnit (q y.val)
      rw [← hj, map_pow]
      exact unit.pow j)
  have bf a : b (f a) = q a := IsLocalization.lift_eq _ a
  have uf : IsUnit (f D) := IsLocalization.Away.algebraMap_isUnit D
  rw [map_prod, IsUnit.prod_iff] at uf
  obtain ⟨g,hg,e⟩ := scale m f (fun i => by
    rw [value, ← AlgHom.map_det]
    exact uf i (Finset.mem_univ _)) b (d := d) (fun i => by
      rw [value, ← AlgHom.map_det,bf,qx])

  have : Algebra.FiniteType k (Localization.Away D) :=
    Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  have hz : g p = 0 := eq_zero_of_forall_algHom k ℂ (fun φ => h (φ.comp g) (by
      intro a ha
      change φ (g a) = 0
      rw [show g a = 0 from hg ha,map_zero]))
  rw [← bf, ← AlgHom.comp_apply, ← e, AlgHom.comp_apply,hz,map_zero]

lemma relation [Finite ι] [Algebra k ℂ] (m : n) (y : ι → GL n ℂ)
    (hd : ∀ i, (y i).val.det = algebraMap k ℂ (d i))
    (h : zClosureOver k {y} = {z | ∀ i, (z i).val.det = (y i).val.det}) (p : P) :
    ev (fun i => (y i).val) p = 0 ↔ p ∈ Ideal.span (Set.range (rel d)) := by
  constructor
  · intro hp
    let := Fintype.ofFinite ι
    have hy (i) : (y i).val.det ≠ 0 := (y i).det.ne_zero
    have dne i : d i ≠ 0 := fun e => hy i (by rw [hd,e,map_zero])
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    refine detect m dne p ?_ (Ideal.Quotient.mkₐ k _) (fun _ a => Ideal.Quotient.eq_zero_iff_mem.mpr a)
    intro g hg
    have det i : (value g i).det = (y i).val.det := ((kill g).mp hg i).trans (hd i).symm
    let z (i) := GeneralLinearGroup.mkOfDetNeZero _ ((det i).trans_ne (hy i))
    have mem : z ∈ zClosureOver k {y} := h.symm ▸ show ∀ i, (z i).val.det = _ from det
    let f (t : ι → GL n ℂ) (j : ι × n × n) := t j.1 j.2.1 j.2.2
    have reg : Regular f := by unfold f; fun_prop
    have eq : EquivariantOver k f := fun _ _ _ => rfl
    rw [← ev_value g]
    change aeval (f z) p = 0
    change aeval (f y) p = 0 at hp
    exact (reg.mv_aeval p).eq_zero_of_mem_zClosureOver (eq.mv_aeval p) (by simpa using hp) mem
  · intro hp
    have hy := (kill (d := d) (k := k) (ev (fun i => (y i).val))).mpr (by rw [value_ev]; exact hd)
    exact hy hp

lemma relation' [Finite ι] [Algebra k ℂ] (m : n) (y : ι → GL n ℂ)
    (hd : ∀ i, (y i).val.det = algebraMap k ℂ (d i))
    (h : zClosureOver k {y} = {z | ∀ i, (z i).val.det = (y i).val.det}) :
    ∀ p : P, aeval (fun t => y t.1 t.2.1 t.2.2) p = 0 ↔
      p ∈ Ideal.span (Set.range (fun i =>
        (of fun a b => X (i,a,b)).det - C (d i))) :=
  relation m y hd h

end
end Det

public theorem IdealStatement.assemblyStep (h : PeriodTheorem) : IdealStatement := by
  change IndependenceOver Fsol at h
  intro ι _ A ha X hx
  have mem i : (X i).P.val.det ∈ Fsol := by
    obtain ⟨c,hc,_,e⟩ := h.det (ha.1 i) (ha.2.1 i) _ (hx i)
    rw [e]
    exact Fsol.mul_mem (Fsol.algebraMap_mem ⟨_,hc⟩) h.tate
  exact ⟨fun i => ⟨_,mem i⟩,fun _ => rfl,
    Det.relation' (k := Fsol) (d := fun i => ⟨_,mem i⟩) 0 (fun i => (X i).P) (fun _ => rfl) (h.generic ha X hx)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

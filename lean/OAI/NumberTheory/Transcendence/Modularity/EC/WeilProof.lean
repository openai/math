module

public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilTheory
import OAI.NumberTheory.Transcendence.Modularity.EC.Primitive
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Descent of the pairing and assembly
-/

noncomputable section
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k L M : Type} [Field k] [Field L] [Field M] {E : EC k} {n : ℕ}

private lemma cq_map (P Q z : E.Pt) (hz : z ≠ 0) (i : k →+* L) :
    (E.map i).chordQuot (P.map i) (Q.map i) (z.map i) = i (E.chordQuot P Q z) := by
  classical
  have e (R : E.Pt) : R.map i = 0 ↔ R = 0 :=
    (Pt.map_zero i) ▸ (Pt.map_injective i.injective).eq_iff
  simp only [chordQuot, ← Pt.map_add, e]
  split
  · simp
  next h =>
    obtain ⟨hp,hq⟩ := not_or.mp h
    have hP := Pt.isAff_iff.mpr hp
    have hQ := Pt.isAff_iff.mpr hq
    have ha := Pt.isAff_iff.mpr hz
    rw [hP.x_map, hP.y_map, hQ.x_map, hQ.y_map, ha.x_map, ha.y_map]
    split
    · rw [map_sub]
    next hs =>
      have es : (E.map i).toAffine.slope (i P.x) (i Q.x) (i P.y) (i Q.y) =
          i (E.toAffine.slope P.x Q.x P.y Q.y) :=
        WeierstrassCurve.Affine.map_slope ..
      rw [(Pt.isAff_iff.mpr hs).x_map, es]
      simp


private lemma wf_map (P z : E.Pt) (hz : z ≠ 0) (i : k →+* L) :
    (E.map i).weilFn n (P.map i) (z.map i) = i (E.weilFn n P z) := by
  rw [weilFn,weilFn,map_prod,← Pt.map_neg]
  refine Finset.prod_congr rfl (fun _ _ => ?_)
  rw [← Pt.map_nsmul,cq_map _ _ _ hz]

private lemma comm_map (P Q : E.Pt) (i : k →+* L) :
    ∀ᶠ z : E.Pt in cofinite, (E.map i).commutator n (P.map i) (Q.map i) (z.map i) =
      i (E.commutator n P Q z) := by
  filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne (-P),
    eventually_cofinite_ne (-Q)] with z hz hp hq
  rw [commutator,commutator,← Pt.map_add,← Pt.map_add,
    wf_map _ _ hz,wf_map _ _ (eq_neg_iff_add_eq_zero.not.mp hp),
    wf_map _ _ hz,wf_map _ _ (eq_neg_iff_add_eq_zero.not.mp hq),map_div₀,map_mul,map_mul]


open Pairing

private def push (i : k →+* L) := TateModule.torMap n (E.mapPt i)

private def value [IsAlgClosed L] (P Q : E.torsion n) (i : k →+* L) : Lˣ :=
  (pair (push i P) (push i Q)).toMul

private lemma value_event [IsAlgClosed L] (P Q : E.torsion n) (i : k →+* L) :
    ∀ᶠ z in cofinite, (E.map i).commutator n (P.val.map i) (Q.val.map i) z = value P Q i :=
  pair_value (push i P) (push i Q)

private lemma value_map [IsAlgClosed L] [IsAlgClosed M] (P Q : E.torsion n)
    (i : k →+* L) (j : L →+* M) :
    j (value P Q i) = value P Q (j.comp i) := by
  have hm := comm_map (n := n) (P.val.map i) (Q.val.map i) j
  rw [Pt.map_map,Pt.map_map] at hm
  have hz := (Pt.map_injective (E := E.map i) j.injective).tendsto_cofinite.eventually
    (value_event P Q (j.comp i))
  obtain ⟨z,hz,hm,hv⟩ := (hz.and (hm.and (value_event P Q i))).exists
  rw [← hv,← hm]
  exact hz


private lemma sep_fixed [Algebra k L] [Normal k L] {x : L} (hx : IsSeparable k x)
    (h : ∀ j : L →ₐ[k] L, j x = x) : ∃ a : k, algebraMap k L a = x := by
  let y : separableClosure k L := ⟨x,mem_separableClosure_iff.mpr hx⟩
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) y).mpr
    (fun σ => Subtype.ext ((σ.toAlgHom.liftNormal_commutes L y).symm.trans (h _)))
  exact ⟨a,congrArg Subtype.val ha⟩

private abbrev bar := algebraMap k (AlgebraicClosure k)

private lemma actual (hn : (n : k) ≠ 0) (P Q : E.torsion n) :
    E.IsWeil n P Q (wei P Q) := by
  let b := value P Q bar
  have hb : b.val ^ n = 1 := by
    have e : b ^ n = 1 := pair_pow _ _
    rw [← Units.val_pow_eq_pow_val,e,Units.val_one]
  have hs : IsSeparable k b.val :=
    (Polynomial.separable_X_pow_sub_C 1 hn one_ne_zero).of_dvd (minpoly.dvd _ _ (by simp [hb]))
  obtain ⟨a,ha⟩ := sep_fixed hs (fun j => by
    have h := value_map P Q bar j.toRingHom
    rw [show j.toRingHom.comp bar = bar from RingHom.ext j.commutes] at h
    exact h)
  let c := Units.mk0 a (fun e => b.ne_zero (by rw [← ha,e,map_zero]))
  suffices E.IsWeil n P Q c by rwa [wei,this.weil]

  intro L _ _ i
  let := i.toAlgebra
  let j : AlgebraicClosure k →ₐ[k] L := IsAlgClosed.lift
  have h := value_map P Q bar j.toRingHom
  rw [show j.toRingHom.comp bar = i from RingHom.ext j.commutes] at h
  have e : i c = value P Q i := (j.commutes a).symm.trans ((congrArg j ha).trans h)
  rw [e]
  exact value_event P Q i


private noncomputable def incBar : kˣ →* (AlgebraicClosure k)ˣ :=
  Units.map (bar (k := k)).toMonoidHom

private lemma incBar_inj : Function.Injective (incBar (k := k)) :=
  fun _ _ e => Units.ext (bar.injective (congrArg Units.val e))

private lemma incBar_wei (hn : (n : k) ≠ 0) (P Q : E.torsion n) :
    incBar (wei P Q) = (pair (push bar P) (push bar Q)).toMul := by
  obtain ⟨_,h,g⟩ := ((actual hn P Q bar).and (value_event P Q bar)).exists
  exact Units.ext (h.symm.trans g)


private lemma weil_law (hn : (n : k) ≠ 0) : WeilLaw E n where
  isWeil := actual hn
  add P Q R := by
    change wei (P+Q) R = wei P R * wei Q R
    apply incBar_inj
    rw [map_mul, incBar_wei hn, incBar_wei hn, incBar_wei hn, map_add, pair_add]
    rfl
  self P := by
    change wei P P = 1
    apply incBar_inj
    rw [incBar_wei hn, pair_self, map_one]
    rfl
  swap P Q := by
    change wei Q P = (wei P Q)⁻¹
    apply incBar_inj
    rw [map_inv, incBar_wei hn, incBar_wei hn, pair_swap]
    rfl
  primitive b := by
    have : NeZero n := ⟨fun e => hn (by rw [e, Nat.cast_zero])⟩
    have hi : Function.Injective (push (E := E) (n := n) bar) :=
      fun _ _ e => Subtype.ext (Pt.map_injective (bar (k := k)).injective (congrArg Subtype.val e))
    change IsPrimitiveRoot (wei (b 0) (b 1)) n
    refine IsPrimitiveRoot.of_map_of_injective ?_ incBar_inj
    rw [incBar_wei hn]
    refine pair_primitive _ _ ?_
    intro a d h
    rw [← map_smul, ← map_smul _ d] at h
    have e := congrArg b.equivFun (hi h)
    exact ⟨by simpa using congrFun e 0, by simpa using congrFun e.symm 1⟩

  hom {F} f P Q := by
    let u := TateModule.torMap n f.pt
    have hu (R) : push bar (u R) = TateModule.torMap n (f.map bar).pt (push bar R) :=
      Subtype.ext ((f.map_pt bar R.val).trans (f.pt_map ..).symm)
    change wei (u P) (u Q) = wei P Q ^ _
    apply incBar_inj
    rw [map_pow, incBar_wei hn, incBar_wei hn, hu, hu, pair_hom, Hom.degree_map]
    rfl


private lemma lower_law (m n : ℕ) (hm : (↑(m*n) : k) ≠ 0) (P Q : E.torsion (m*n)) :
    wei (lower P) (lower Q) = wei P Q ^ m := by
  have h : m*n ≠ 0 := fun e => hm (by rw [e,Nat.cast_zero])
  have hn : (n : k) ≠ 0 := fun e => hm (by rw [Nat.cast_mul,e,mul_zero])
  have e (R : E.torsion (m*n)) : push bar (lower R) = lower (push bar R) :=
    Subtype.ext (Pt.map_nsmul ..)
  apply incBar_inj
  rw [map_pow,incBar_wei hm,incBar_wei hn,e,e,pair_lower h]
  rfl


public theorem WeilTheory.assemblyStep : WeilTheory where
  law _ := weil_law

public theorem LevelWeilTheory.assemblyStep : LevelWeilTheory where
  lower E m n h P Q := lower_law m n (by exact_mod_cast h) P Q

end OAI.NumberTheory.Transcendence.Modularity.EC

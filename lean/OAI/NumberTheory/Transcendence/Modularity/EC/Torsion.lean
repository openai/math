module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Multiplication
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateBasis
import OAI.NumberTheory.Transcendence.Modularity.EC.MapFiber
import Mathlib.Data.Nat.Factorization.Induction

/-! Torsion of elliptic curves over algebraically closed fields. -/

public section

namespace OAI.NumberTheory.Transcendence.Modularity

open Module Function

namespace TateModule

variable {G : Type*} [AddCommGroup G] {m n : ℕ} {ι : Type*} [Fintype ι]

private def torSplit (m n : ℕ) : torsion G (m*n) →+ torsion G m × torsion G n where
  toFun x :=
    (⟨n • x.val, (mem_torsion ..).mpr ((mul_smul ..).symm.trans x.2)⟩,
      ⟨m • x.val,(mem_torsion ..).mpr (by rw [← mul_smul,mul_comm]; exact x.2)⟩)
  map_zero' := Prod.ext (Subtype.ext (nsmul_zero n)) (Subtype.ext (nsmul_zero m))
  map_add' _ _ := Prod.ext (Subtype.ext (smul_add ..)) (Subtype.ext (smul_add ..))


private lemma torSplit_bijective (h : m.Coprime n) : Bijective (torSplit (G := G) m n) := by
  obtain ⟨a,b,hab⟩ := h.isCoprime
  have id (x : G) : x = a • m • x + b • n • x := by
    simpa [add_smul,mul_smul] using (congrArg (· • x) hab).symm
  constructor
  · intro x y he
    have hn : n • x.val = n • y.val := congrArg (fun p => p.1.val) he
    have hm : m • x.val = m • y.val := congrArg (fun p => p.2.val) he
    apply Subtype.ext; rw [id x,hn,hm,← id]
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rw [mem_torsion] at hx hy
    have hn : n • (b • x + a • y) = x := by
      rw [smul_add,smul_comm n b,smul_comm n a,hy]
      simpa [hx] using (id x).symm
    have hm : m • (b • x + a • y) = y := by
      rw [smul_add,smul_comm m b,smul_comm m a,hx]
      simpa [hy] using (id y).symm
    exact ⟨⟨_,(mem_torsion ..).mpr (by rw [mul_smul,hn,hx])⟩,
      Prod.ext (Subtype.ext hn) (Subtype.ext hm)⟩


lemma torsion_basis_mul (h : m.Coprime n)
    (hm : Nonempty (Basis ι (ZMod m) (torsion G m)))
    (hn : Nonempty (Basis ι (ZMod n) (torsion G n))) :
    Nonempty (Basis ι (ZMod (m*n)) (torsion G (m*n))) := by
  obtain ⟨a⟩ := hm
  obtain ⟨b⟩ := hn
  let zip : (ι → ZMod m) × (ι → ZMod n) ≃+ (ι → ZMod m × ZMod n) :=
    { (Equiv.arrowProdEquivProdArrow _ _ _).symm with map_add' := fun _ _ => rfl }
  let e : torsion G (m*n) ≃+ (ι → ZMod (m*n)) :=
    (AddEquiv.ofBijective _ (torSplit_bijective h)).trans <|
      (AddEquiv.prodCongr a.equivFun.toAddEquiv b.equivFun.toAddEquiv).trans <| zip.trans <|
        AddEquiv.piCongrRight (fun _ => (ZMod.chineseRemainder h).symm.toAddEquiv)
  exact ⟨Basis.ofEquivFun (e.toLinearEquiv (fun c x =>
    (e.toAddMonoidHom.toZModLinearMap _).map_smul c x))⟩

end TateModule


namespace EC

variable {k K : Type} [Field k] [Field K] [IsAlgClosed k]
variable (E : EC k) {n : ℕ}

omit [IsAlgClosed k] in
lemma torsion_eq_ker (n : ℕ) : E.torsion n = (n : E.End).pt.ker := by
  ext x; rw [TateModule.mem_torsion,AddMonoidHom.mem_ker,Hom.natCast_pt]

lemma finite_torsion (hn : n ≠ 0) : _root_.Finite (E.torsion n) := by
  rw [torsion_eq_ker]
  exact Hom.finite_ker (Nat.cast_ne_zero.mpr hn)

instance [NeZero n] : _root_.Finite (E.torsion n) := E.finite_torsion (NeZero.ne n)

lemma card_torsion (hn : (n : k) ≠ 0) : Nat.card (E.torsion n) = n ^ 2 := by
  have := Hom.etale_natCast (E := E) n hn.isUnit
  rw [torsion_eq_ker, ← Hom.degree_eq_card_ker, Hom.degree_natCast]

variable {p : ℕ} [Fact p.Prime]

lemma tate_basis (hp : (p : k) ≠ 0) :
    Nonempty (Basis (Fin 2) ℤ_[p] (E.Tate p)) :=
  TateModule.nonempty_basis_of_card (E.nsmul_surjective (NeZero.ne p)) (by
    rw [Fintype.card_fin]; exact E.card_torsion hp)

lemma torsion_basis (hn : (n : k) ≠ 0) :
    Nonempty (Basis (Fin 2) (ZMod n) (E.torsion n)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hn
  | one =>
    have : Subsingleton (E.torsion 1) := Module.subsingleton (R := ZMod 1) _
    exact ⟨Basis.ofEquivFun (LinearEquiv.ofSubsingleton ..)⟩
  | prime_pow q m hq hm =>
    have : Fact q.Prime := ⟨hq⟩
    have hx : (q : k) ≠ 0 := fun e => hn (by rw [Nat.cast_pow,e,zero_pow hm.ne'])
    obtain ⟨a⟩ := E.tate_basis hx
    exact ⟨TateModule.redBasis a (E.nsmul_surjective hq.ne_zero) m⟩
  | coprime a b _ _ h iha ihb =>
    rw [Nat.cast_mul,mul_ne_zero_iff] at hn
    exact TateModule.torsion_basis_mul h (iha hn.1) (ihb hn.2)

private lemma descend (i : k →+* K) {A : Type} [CommRing A] [Algebra k A] [Module.Finite k A]
    (a : A →+* K) (ha : a.comp (algebraMap k A) = i) :
    ∃ b : A →+* k, b.comp (algebraMap k A) = RingHom.id k ∧ i.comp b = a := by
  let := i.toAlgebra
  let j : A →ₐ[k] K := ⟨a,RingHom.congr_fun ha⟩
  have := Module.Finite.of_surjective j.rangeRestrict.toLinearMap j.rangeRestrict_surjective
  let e : k ≃+* j.range := RingEquiv.ofBijective _
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let b := e.symm.toRingHom.comp j.rangeRestrict.toRingHom
  have hb : i.comp b = a :=
    RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (j.rangeRestrict x))
  exact ⟨b,RingHom.ext fun x => i.injective ((RingHom.congr_fun hb
    (algebraMap k A x)).trans (RingHom.congr_fun ha x)),hb⟩

variable (i : k →+* K)

lemma Hom.of_act_eq_map {E F : EC k} {f : E.Hom F} (hf : f ≠ 0)
    {P : (E.map i).Pt} {Q : F.Pt} (h : f.act i P = Q.map i) :
    ∃ P' : E.Pt, P'.map i = P := by
  have := (f.over_field hf).1
  obtain ⟨b,hb,e⟩ := descend i _ (f.fiberEval_comp Q i P h)
  obtain ⟨P',h',rfl⟩ := f.fiberEval_surj Q _ b hb
  erw [fiberEval_map,fiberEval_eq_iff] at e
  exact ⟨P',Pt.ext e.2⟩


lemma of_nsmul_eq_zero (hn : n ≠ 0) {P : (E.map i).Pt} (h : n • P = 0) :
    ∃ P' : E.Pt, P'.map i = P :=
  Hom.of_act_eq_map i (f := (n : E.End)) (Nat.cast_ne_zero.mpr hn)
    (Q := 0) (by simpa using h)

lemma torMap_bijective (hn : n ≠ 0) :
    Bijective (TateModule.torMap n (E.mapPt i)) := by
  refine ⟨fun _ _ h => Subtype.ext (Pt.map_injective i.injective (congrArg Subtype.val h)), ?_⟩
  rintro ⟨P,h⟩
  obtain ⟨P,rfl⟩ := E.of_nsmul_eq_zero i hn h
  exact ⟨⟨P,(TateModule.mem_torsion ..).mpr (Pt.map_injective i.injective (by
    dsimp only; rw [Pt.map_nsmul,Pt.map_zero]; exact h))⟩,rfl⟩

variable (p)

lemma mapTate_bijective : Bijective (E.mapTate p i) :=
  TateModule.induced_bijective_of_torMap (fun _ =>
    torMap_bijective _ _ (pow_ne_zero _ (NeZero.ne p)))

lemma mapToTate_bijective {E'} (h : E.map i = E') : Bijective (E.mapToTate p i h) := by
  subst E'; exact mapTate_bijective ..

end EC
end OAI.NumberTheory.Transcendence.Modularity

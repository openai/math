module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilDef
public import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion

/-!
# Interface: Weil pairing over fields

Internal assembly nodes `WeilTheory`, `LevelWeilTheory`.
-/

@[expose] public section

open Module

namespace OAI.NumberTheory.Transcendence.Modularity.EC

structure WeilLaw {k : Type} [Field k] (E : EC k) (n : ℕ) : Prop where
  isWeil (P Q : E.torsion n) : E.IsWeil n P Q (E.weil n P Q)
  add (P Q R : E.torsion n) :
    E.weil n (P.val + Q.val) R = E.weil n P R * E.weil n Q R
  self (P : E.torsion n) : E.weil n P P = 1
  swap (P Q : E.torsion n) : E.weil n Q P = (E.weil n P Q)⁻¹
  primitive (b : Basis (Fin 2) (ZMod n) (E.torsion n)) :
    IsPrimitiveRoot (E.weil n (b 0) (b 1)) n
  hom {F : EC k} (f : E.Hom F) (P Q : E.torsion n) :
    F.weil n (f.pt P) (f.pt Q) = E.weil n P Q ^ f.degree

class WeilTheory : Prop where
  law {k : Type} [Field k] (E : EC k) {n : ℕ} (hn : (n : k) ≠ 0) : WeilLaw E n

class LevelWeilTheory : Prop where
  lower {k : Type} [Field k] [CharZero k] (E : EC k)
      (m n : ℕ) (h : m*n ≠ 0)
      (P Q : E.torsion (m*n)) :
    E.weil n (m • P.val) (m • Q.val) = E.weil (m*n) P Q ^ m

variable {k K : Type} [Field k] [Field K]
    {E : EC k} {n : ℕ}

lemma IsWeil.map {P Q : E.Pt} {c} (h : E.IsWeil n P Q c) (i : k →+* K) :
    (E.map i).IsWeil n (P.map i) (Q.map i) (Units.map i c) := by
  intro L _ _ j
  rw [Pt.map_map,Pt.map_map]
  exact h (j.comp i)

lemma IsWeil.unique {P Q : E.Pt} {c c'} (h : E.IsWeil n P Q c) (h' : E.IsWeil n P Q c') :
    c = c' := by
  let i := algebraMap k (AlgebraicClosure k)
  obtain ⟨_,hc,hc'⟩ := ((h i).and (h' i)).exists
  exact Units.ext (i.injective (hc.symm.trans hc'))

lemma IsWeil.weil {P Q : E.Pt} {c} (h : E.IsWeil n P Q c) : E.weil n P Q = c := by
  have he : ∃ c, E.IsWeil n P Q c := ⟨_,h⟩
  rw [EC.weil,dite_eq_left he]
  exact IsWeil.unique he.choose_spec h

noncomputable abbrev wei (P Q : E.torsion n) := E.weil n P Q

namespace WeilLaw

variable (h : WeilLaw E n)
include h

lemma map (P Q : E.torsion n) (i : k →+* K) :
    (E.map i).weil n (P.val.map i) (Q.val.map i) = Units.map i (wei P Q) :=
  IsWeil.weil (IsWeil.map (h.isWeil P Q) i)

lemma iso {F : EC k} (σ : E.Iso F) (P Q : E.torsion n) :
    F.weil n (σ.pt P) (σ.pt Q) = E.weil n P Q := by
  rw [← Iso.hom_pt,← Iso.hom_pt,h.hom,σ.degree,pow_one]

lemma add_left (P Q R : E.torsion n) :
    wei (P + Q) R = wei P R * wei Q R := h.add ..

lemma alt (P Q : E.torsion n) : wei P Q = (wei Q P)⁻¹ := h.swap ..

lemma add_right (P Q R : E.torsion n) :
    wei P (Q + R) = wei P Q * wei P R := by
  rw [h.alt,h.add_left,mul_inv,← h.alt,← h.alt]

lemma zero_left (P : E.torsion n) : wei 0 P = 1 := by
  simpa using (h.add_left 0 0 P).symm

noncomputable def left (h : WeilLaw E n) (P : E.torsion n) : E.torsion n →+ Additive kˣ where
  toFun Q := .ofMul (wei Q P)
  map_zero' := h.zero_left P
  map_add' _ _ := h.add_left ..

lemma zsmul_left (a : ℤ) (P Q : E.torsion n) :
    wei (a • P) Q = wei P Q ^ a :=
  map_zsmul (left h Q) a P

lemma zsmul_right (a : ℤ) (P Q : E.torsion n) :
    wei P (a • Q) = wei P Q ^ a := by
  rw [h.alt,h.zsmul_left,← inv_zpow,← h.alt]

lemma pow (P Q : E.torsion n) : wei P Q ^ n = 1 := by
  rw [← zpow_natCast,← h.zsmul_left,natCast_zsmul,show n • P = 0 from Subtype.ext P.2,h.zero_left]


lemma determinant (P Q : E.torsion n) (a b c d : ZMod n) :
    wei (a • P + c • Q) (b • P + d • Q) = wei ((a*d - b*c) • P) Q := by
  have hP : wei P P = 1 := h.self P
  have hQ : wei Q Q = 1 := h.self Q
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective d
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub]
  simp only [Int.cast_smul_eq_zsmul,h.add_left,h.add_right,h.zsmul_left,h.zsmul_right,
    hP,hQ,h.alt Q P,one_zpow,one_mul,mul_one,zpow_sub,← zpow_mul]
  rw [mul_comm d, inv_zpow]

lemma det_pow [NeZero n] (P Q : E.torsion n) (a b c d : ZMod n) :
    wei (a • P + c • Q) (b • P + d • Q) = wei P Q ^ (a*d - b*c).val := by
  rw [h.determinant, ← zpow_natCast, ← h.zsmul_left, ← Int.cast_smul_eq_zsmul (R := ZMod n),
    Int.cast_natCast,ZMod.natCast_zmod_val]


lemma det_torsion [NeZero n] (b : Basis (Fin 2) (ZMod n) (E.torsion n)) (f : E.End) :
    (LinearMap.toMatrix b b (TateModule.torMap n f.pt)).det = f.degree := by
  let u := TateModule.torMap n f.pt
  let A := LinearMap.toMatrix b b u
  have hu (j) : u (b j) = A 0 j • b 0 + A 1 j • b 1 := by
    simp only [A, LinearMap.toMatrix_apply]
    simpa only [Fin.sum_univ_two] using (b.sum_repr (u (b j))).symm
  have hp : IsPrimitiveRoot (wei (b 0) (b 1)) n := h.primitive b
  have hh : wei (u (b 0)) (u (b 1)) = wei (b 0) (b 1) ^ f.degree := h.hom f (b 0) (b 1)
  rw [hu,hu,h.det_pow, ← Matrix.det_fin_two, pow_eq_pow_iff_modEq,
      ← hp.eq_orderOf, ← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] at hh
  exact hh

end WeilLaw

lemma Hom.det_tate [WeilTheory] [IsAlgClosed k] {p : ℕ} [Fact p.Prime]
    (f : E.End) (hp : (p : k) ≠ 0) : LinearMap.det (f.tate p) = f.degree := by
  obtain ⟨b⟩ := E.tate_basis hp
  rw [← LinearMap.det_toMatrix b]
  have hs := E.nsmul_surjective (NeZero.ne p)
  refine PadicInt.ext_of_toZModPow.mp (fun m => ?_)
  have hh := (WeilTheory.law E (n := p^m) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hp)).det_torsion
    (TateModule.redBasis b hs m) f
  rw [RingHom.map_det,_root_.map_natCast]
  rw [TateModule.toMatrix_redBasis] at hh
  exact hh

end OAI.NumberTheory.Transcendence.Modularity.EC

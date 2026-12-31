module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CotangentSlopeLaw.Slope
public import OAI.NumberTheory.Langlands.AG.EQC.BudgetStep
import OAI.NumberTheory.Langlands.ArborExpand
import OAI.NumberTheory.Langlands.AG.Tangent.Extract
import OAI.NumberTheory.Langlands.BudgetDet
import OAI.NumberTheory.Langlands.AG.BudgetDesc
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.BundTensor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cotangent slope via a graph

On a graph over the principal point, the image coordinate line has a
pure root quotient since purity can be detected at the principal point.
Combining the budget Shade there with the section paying the image
pointwise gives a Shade that descends to the principal stage.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Tangent

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

lemma determines_principal (hx : Reduced X)
    {P : ∀ {A}, X A → Prop} {A} (x : X A) (p) (hp : G.PrincipalPoint (point x p))
    (h : P x) : Determines G P := by
  intro M N hM hN f g hd
  let D : Bund X := ⟨_,hM⟩
  let s := QC.Sec.ofHom (QC.curry D ((QC.tensorLid _).hom ≫ (f.hom - g.hom)))
  have eq {B} (y : X B) (t : M.val.obj y) :
      QC.happ (s.eval y) t = f.hom.app y t - g.hom.app y t := by
    change f.hom.app y ((1:B) • t) - g.hom.app y ((1:B) • t) = _
    rw [one_smul]
  have e {B} (y : X B) : s.eval y = 0 ↔ ∀ t, f.hom.app y t = g.hom.app y t := by
    refine ⟨fun e t => sub_eq_zero.mp ?_, fun e => QC.happ_ext (fun t => ?_)⟩
    · rw [← eq, e]; rfl
    · rw [eq,e,sub_self]; rfl
  have hs : G.Stable s.zeroSet := by
    intro a
    induction a using Pt.inductionField with
    | point K a =>
      rw [ptMap_point, ptMap_point, QC.Sec.zeroSet_field, QC.Sec.zeroSet_field, e, e]
      have ed : G.Edge a _ _ := ⟨rfl,rfl⟩
      constructor
      · intro k t
        obtain ⟨t,rfl⟩ := (M.act_bij ed).2 t
        rw [f.app_act, g.app_act, k]
      · intro k t
        apply (N.act_bij ed).1
        rw [← f.app_act, ← g.app_act, k]
  have eh := hp (s.isClosed_zeroSet (QC.IsBundle.homObj _ hN)) hs
    (s.mem_zeroSet ((e _).mpr (hd x h)) p)
  apply EQC.hom_ext
  apply QC.hom_ext_dense hx hN
  refine dense_univ.mono ?_
  intro a
  induction a using Pt.inductionField with
  | point K y =>
    intro hy
    rw [← eh, QC.Sec.zeroSet_field,e] at hy
    exact ⟨_,y,_,rfl,hy⟩

end OAI.NumberTheory.Langlands.AG.Tangent

namespace OAI.NumberTheory.Langlands.AG.EQC.BudgetDiagram

open _root_.CategoryTheory Space EPicR

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma cls_one {m} {L : ELine G} (h : L.sheaf.val.HasRank m) (hy : m = 1) :
    cls (L.sheaf.det h) = cls L := by
  subst m
  exact congrArg RealCoeff.of (det_one _)

lemma cls_zero {m} {M : EQC G} (h : M.val.HasRank m) (hy : m = 0) :
    cls (M.det h) = 0 := by
  subst m
  rw [cls,det_zero,map_zero]

variable {M : EQC G} {L : ELine G} {x : X.Pt} (D : BudgetDiagram p M L.sheaf x)

lemma lineRanks : D.r = 1 ∧ D.s = 0 := by
  obtain ⟨K,_,_,y,_⟩ := D.good
  have e := D.ses.middle.fiberRank (point y ⊥)
  erw [(L.pull D.F).isLine.fiberRank] at e
  have := D.pos
  omega

def quotientLine : ELine D.groupoid := ⟨D.Q, show D.Q.val.HasRank 1 from D.lineRanks.1 ▸ D.rank⟩

lemma midCls : cls (D.I.det D.ses.left) = cls (L.pull D.F) := by
  have e : cls ((L.pull D.F).sheaf.det D.ses.middle) =
      cls (D.I.det D.ses.left) + cls (D.C.det D.ses.right) := by
    simp only [cls, ← map_add]
    exact congrArg RealCoeff.of (det_exact _ _ D.ses)
  rw [cls_zero _ D.lineRanks.2, add_zero, cls_one _ (by simp [D.lineRanks])] at e
  exact e.symm

end OAI.NumberTheory.Langlands.AG.EQC.BudgetDiagram

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space EQC EPicR

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma EPicR.Shade.nsmulPos {a : EPicR G} {U} (h : Shade a U) {m : ℕ} (hm : 0 < m) :
    Shade (m • a) U := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact h.smul (Nat.cast_pos.mpr hm)

lemma root_shade [PerfectLocal p X] [PerfectLocal p G.arr] [ProperDescent k]
    {x : X.Pt} {M : EQC G} {L : ELine G} (D : BudgetDiagram p M L.sheaf x)
    {K : Type} [Field K] [Algebra k K] (y : D.base (CommAlgCat.of k K))
    (ey : ptMap D.f (point y ⊥) = x) (hy : Function.Bijective (D.t.hom.app y))
    {b : EPicR G} (hb : RealCoeff.Rational b)
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r) {B : ELine D.groupoid}
    (e : cls D.quotientLine = m • cls B)
    {U} (hu : point y ⊥ ∈ U)
    (hs : Shade (EPicR.pull D.F b + r • cls B) U) :
    m • b + r • cls L ∈ G.weakAt x := by
  obtain ⟨V,hv,h⟩ := shade_det D.rank D.ses.left D.t
  have cr : cls (D.Q.det D.rank) = cls D.quotientLine :=
    BudgetDiagram.cls_one (L := D.quotientLine) D.rank D.lineRanks.1
  rw [D.midCls,cr,e] at hv
  have := D.perfect
  have := D.perfect_arr
  refine Shade.weakAt (U := ptMap D.f '' (U ∩ V)) ?_ ⟨_,⟨hu,(h K y).mpr hy⟩,ey⟩
  apply Shade.desc p D.F (PerfectLocal.reduced p) (PerfectLocal.reduced p)
    D.closed D.onto D.onto_arr
  · apply RealCoeff.Rational.add
    · rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact hb.smul _
    · rw [cls, ← map_nsmul]; exact RealCoeff.rational_of _
  · rw [map_add, map_nsmul, map_nsmul, pull_cls]
    convert (hs.nsmulPos hm).add (hv.nsmulPos hr) using 1
    rw [smul_add, smul_sub, smul_comm m r]
    abel
  · exact fun F _ _ _ y y' ey hmem => D.unique F y y' ey ((h F y).mp hmem.2)


lemma root_adjust {x : X.Pt} {b c a : EPicR G} {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hb : b ∈ G.weak) {δ : ℝ} (hδ : 0 ≤ δ) (hf : a - δ • b ∈ G.weak)
    (h : m • (b+b) + r • c ∈ G.weakAt x) :
    a + a + (δ / m) • c ∈ G.weakAt x := by
  intro u hu
  have h := h u hu
  have hb := hb u
  have hf := hf u
  rw [map_sub,map_smul,smul_eq_mul] at hf
  rw [map_add,map_nsmul,map_nsmul,map_add,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [map_add,map_add,map_smul,smul_eq_mul]
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ : 0 ≤ (m : ℝ) * (u.eval b + u.eval b) + u.eval c := by
    rcases le_total (u.eval c) 0 with v|v
    · linarith [mul_le_mul_of_nonpos_right hr v]
    · exact add_nonneg (mul_nonneg hm.le (add_nonneg hb hb)) v
  have h₂ := mul_nonneg (div_nonneg hδ hm.le) h₁
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hm.ne'] at h₂
  linarith

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Tangent EQC

section

variable {R : Roster} {X : Space R.k}

lemma point_perfect (x : X.Pt) : ∃ (K : Type) (_ : Field K) (_ : Algebra R.k K)
    (_ : PerfectRing K R.p) (y : X (CommAlgCat.of R.k K)), point y ⊥ = x := by
  induction x using Pt.inductionField with
  | point K x =>
    have := ZeroCast.algebra R.k (AlgebraicClosure K) R.p
    have := ZeroCast.charP (R := AlgebraicClosure K) R.p
    let φ : CommAlgCat.of R.k K ⟶ CommAlgCat.of R.k (AlgebraicClosure K) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K _)
    exact ⟨_,_,_, inferInstance, X.map φ x,
      (point_map ..).trans (congrArg _ (Subsingleton.elim ..))⟩

variable {S : Shape R} {G : GD X} {K : Type} [Field K] [Algebra R.k K]

lemma ne_of_epi {M : EQC G} {L : ELine G} (s : M ⟶ L.sheaf)
    (x : X (CommAlgCat.of R.k K)) (h : Function.Surjective (s.hom.app x)) :
    s.hom.appL x ≠ 0 := by
  have : Nontrivial (L.sheaf.val.obj x) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [(L.isLine x).finrank]; decide)
  intro e
  obtain ⟨v,hv⟩ := exists_ne (0 : L.sheaf.val.obj x)
  obtain ⟨t,rfl⟩ := h v
  exact hv (LinearMap.congr_fun e t)

variable {ι : Type} {E : ι → EQC G} {i : ι}

lemma word_rank {n} (h : (E i).val.HasRank n) (m : ℕ) :
    ∃ d, (word E (List.replicate m i)).val.HasRank d := by
  induction m with
  | zero => exact ⟨1, QC.unit_isLine X⟩
  | succ m ih =>
    obtain ⟨_,h'⟩ := ih
    exact ⟨_,h.tensor h'⟩

variable [ProperDescent R.k] [BudgetGraphAPI R.k R.p]
  [PerfectLocal R.p X] [PerfectLocal R.p G.arr] [PerfectRing K R.p]

open EPicR

lemma root_coupon {j : S.Panel} {f} (g : G.Map (S.gd 1) f) {B : ELine G}
    (q : (EQC.pull g).obj (S.cotangent j).eqc ⟶ B.sheaf) (hq : QC.Surjective q.hom)
    {b : EPicR G} (hb : ((EQC.pull g).obj (S.activePane j).dst.eqc).Budget R.p b)
    {x : X (CommAlgCat.of R.k K)} (hx : G.PrincipalPoint (point x ⊥)) :
    ∃ r : ℕ, 0 < r ∧ ∃ U, point x ⊥ ∈ U ∧ Shade (b + b + r • cls B) U := by
  obtain ⟨z,hz⟩ := S.expand_cotangent j g q (ne_of_epi q x (hq x))
  obtain ⟨_,hr⟩ := hb.rank
  obtain ⟨D⟩ := BudgetGraphAPI.diagram (p := R.p) z hr (hr.tensor B.isLine) x hx hz
  exact ⟨D.r,D.pos,hb.diagram_shade hb D⟩

lemma coupon {j : S.Panel} {f} (g : G.Map (S.gd 1) f)
    (e : E i ≅ (EQC.pull g).obj (S.cotangent j).eqc)
    {m : ℕ} {L Q : ELine G}
    (s : word E (List.replicate (m+1) i) ⟶ Q.sheaf) (t : Q.sheaf ⟶ L.sheaf)
    (hs : QC.Surjective s.hom) (hp : FiberPure (s ≫ t))
    {b : EPicR G} (hb : ((EQC.pull g).obj (S.activePane j).dst.eqc).Budget R.p b)
    {x : X (CommAlgCat.of R.k K)} (hx : G.PrincipalPoint (point x ⊥))
    (hn : point x ⊥ ∈ QC.surjLocus (s ≫ t).hom) :
    ∃ B : ELine G, cls Q = (m+1) • cls B ∧
      ∃ r : ℕ, 0 < r ∧ ∃ U, point x ⊥ ∈ U ∧ Shade (b + b + r • cls B) U := by
  let e' := (EQC.forget G).mapIso e.symm
  have hr := (S.cotangent_rank j).pull f
  have hr' : (E i).val.HasRank _ := fun _ x => (hr x).equiv (QC.appEquiv e' x)
  obtain ⟨_,y,p,eq,pure⟩ := hp.factor L Q s t hn
  rw [← eq] at hx
  obtain ⟨B,q,hq,h⟩ := extract' Q s hr'.isBundle hs
    (determines_principal (PerfectLocal.reduced R.p) y p hx pure)
  rw [eq] at hx
  refine ⟨B, ?_, root_coupon g (e.inv ≫ q) ?_ hb hx⟩
  · rw [cls,h,map_nsmul]; rfl
  · exact fun _ y => (hq y).comp (QC.appEquiv e' y).surjective

lemma diagram_slope {j : S.Panel} {f} (g : G.Map (S.gd 1) f)
    (e : E i ≅ (EQC.pull g).obj (S.cotangent j).eqc)
    {m : ℕ} {L : ELine G} (c : word E (List.replicate (m+1) i) ⟶ L.sheaf)
    (hp : FiberPure c)
    {a δ} (hδ : 0 ≤ δ) (hb : ((EQC.pull g).obj (S.activePane j).dst.eqc).Funds R.p a δ)
    (x : X (CommAlgCat.of R.k K)) (hn : point x ⊥ ∈ QC.surjLocus c.hom)
    (D : BudgetDiagram R.p (word E (List.replicate (m+1) i)) L.sheaf (point x ⊥))
    (y : D.base (CommAlgCat.of R.k K)) (eD : D.q ≫ D.t ≫ D.i = (EQC.pull D.F).map c)
    (ey : D.f.app y = x) (hy : D.groupoid.PrincipalPoint (point y ⊥))
    (byy : Function.Bijective (D.t.hom.app y)) :
    a + a + (δ / ((m+1 : ℕ) : ℝ)) • cls L ∈ G.weakAt (point x ⊥) := by
  have := D.perfect
  have := D.perfect_arr
  obtain ⟨b,hb,hf⟩ := hb
  let EY j := (EQC.pull D.F).obj (E j)
  obtain ⟨B,hB,r,hr,U,hu,hs⟩ := coupon (E := EY) (i := i) (j := j) (m := m)
    (D.F.trans g) ((EQC.pull D.F).mapIso e)
    (L := L.pull D.F) (Q := D.quotientLine) D.q (D.t ≫ D.i) D.surj
    (by erw [eD]; exact hp.pull D.F)
    (hb.pull D.F) hy (by
      erw [eD]
      rw [QC.surjLocus_field]
      rw [QC.surjLocus_field, ← ey] at hn
      exact hn)
  · apply root_adjust (Nat.succ_pos m) hr hb.weak hδ hf
    exact root_shade D y (by rw [ptMap_point,ey]) byy (hb.rational.add hb.rational)
      (Nat.succ_pos m) hr hB hu (by rw [map_add]; exact hs)

end

public theorem cotangentSlopeLaw_of_budgets
    (pd : ∀ R : Roster, ProperDescent R.k)
    (bd : ∀ R : Roster, BudgetGraphAPI R.k R.p) :
    CotangentSlopeLaw := by
  intro R S j X G _ _ f g ι E i m L e c hm hp a δ hδ h x hx hn
  have := pd R
  have := bd R
  obtain _|m := m
  · cases hm
  obtain ⟨K,_,_,_,x,rfl⟩ := point_perfect x
  have hr := (S.cotangent_rank j).pull f
  have hr' : (E i).val.HasRank _ := fun _ y =>
    (hr y).equiv (QC.appEquiv ((EQC.forget G).mapIso e.symm) y)
  obtain ⟨d,hw⟩ := word_rank hr' (m+1)
  have hne := ne_of_epi c x ((QC.surjLocus_field _ _).mp hn)
  obtain ⟨D,y,eD,ey,hy,hb⟩ :=
    BudgetGraphAPI.diagram_at (p := R.p) c hw L.isLine x hx hne
  exact diagram_slope g e c hp hδ h x hn D y eD ey hy hb

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

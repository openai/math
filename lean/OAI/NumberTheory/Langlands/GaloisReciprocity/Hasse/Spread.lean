module

import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Dimension
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Gates
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Spread
import OAI.NumberTheory.Langlands.AG.InvSystem.MorePB

/-!
# Spread torsors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable {X X' X'' : Spc} {G : Type} [Group G]
  {S : TorsorCover G X} {S' : TorsorCover G X'} {S'' : TorsorCover G X''}

def TMap (S : TorsorCover G X) (S' : TorsorCover G X') (u : X ⟶ X') : Prop :=
  ∃ j, j ≫ S'.π = S.π ≫ u ∧ ∀ g, S.right g ≫ j = j ≫ S'.right g

lemma TMap.trans {u : X ⟶ X'} {v : X' ⟶ X''}
    (a : TMap S S' u) (b : TMap S' S'' v) :
    TMap S S'' (u ≫ v) := by
  obtain ⟨j,e,c⟩ := a
  obtain ⟨k,f,d⟩ := b
  exact ⟨j ≫ k, by rw [Category.assoc,f,← Category.assoc,e,Category.assoc], fun g =>
    by rw [← Category.assoc,c,Category.assoc,d,Category.assoc]⟩

lemma pullMap (S : TorsorCover G X) (u : X' ⟶ X) : TMap (S.pull u) S u :=
  ⟨_,pb.condition ..,fun _ => rfl⟩

namespace Spread

open Filter

variable {I : Type} [Preorder I] {s : InvSystem ℤ I} {i : ∀ a, X ⟶ s.obj a}


private lemma tail [IsDirectedOrder I] (a : I) : IsDirectedOrder (Set.Ici a) :=
  ⟨fun b c => let ⟨z,e,f⟩ := exists_ge_ge b.val c.val; ⟨⟨z,b.prop.trans e⟩,e,f⟩⟩

variable [Nonempty I] [IsDirectedOrder I] [AffineSpreadLaw]

private lemma lifts (lim : s.IsAffineLimit i)
    {f : X' ⟶ X''} (hf : LocallyFinitePresentation f)
    {D : Type} [Finite D] (v : D → (X ⟶ X'))
    (w : ∀ a, s.obj a ⟶ X'') (c : ∀ {a b} (e : a ≤ b), s.map e ≫ w a = w b)
    (eq : ∀ g a, v g ≫ f = i a ≫ w a) :
    ∃ b, ∀ g, ∃ u, i b ≫ u = v g ∧ u ≫ f = w b := by
  have h (g) : ∀ᶠ b in atTop, ∃ u, i b ≫ u = v g ∧ u ≫ f = w b := by
    obtain ⟨a⟩ := (inferInstance : Nonempty I)
    obtain ⟨b,e,u,h,k⟩ := (lim.law.approx_lfp hf).lift _ _ (eq g a)
    filter_upwards [eventually_ge_atTop b] with z hz
    exact ⟨s.map hz ≫ u, by rw [← Category.assoc, lim.comm, h],
      by rw [Category.assoc,k,c,c]⟩
  exact (eventually_all.mpr h).exists


variable [Gates] [Finite G]

private lemma extend (S : TorsorCover G X) (lim : s.IsAffineLimit i)
    (dense : ∀ a, DenseRange (ptMap (i a)))
    {a : I} [QcqsScheme X'] {p : X' ⟶ s.obj a} {j : S.Y ⟶ X'}
    (sq : IsPullback j S.π p (i a)) (et : Etale p) (fin : FiniteMap p) :
    ∃ b T, TMap S T (i b) := by
  have := tail a
  obtain ⟨q,l,h⟩ := lim.exists_baseChange sq.flip
  let w (b) : (s.baseChange p).obj b ⟶ s.obj a := pb.snd .. ≫ p
  have e (g b) : (S.right g ≫ j) ≫ p = q b ≫ w b := by
    dsimp only [w]
    erw [← Category.assoc (q b), (h b).2, Category.assoc,sq.w, ← Category.assoc,S.over]
  obtain ⟨b,t⟩ := lifts l et.smooth.locallyFinitePresentation (fun g => S.right g ≫ j)
    w (fun _ => rfl) e
  choose u hc hu using t
  let B := (s.baseChange p).obj b
  let r (g) : B ⟶ B := pb.lift (pb.fst ..) (u g) (by rw [hu]; exact pb.condition ..)

  have c (g) : S.right g ≫ q b = q b ≫ r g := by
    apply pb.hom_ext
    · change S.right g ≫ q b ≫ pb.fst .. = q b ≫ pb.fst ..
      rw [← (h b).1.w, ← Category.assoc, S.over]
    · change S.right g ≫ q b ≫ pb.snd .. = q b ≫ u g
      rw [hc,(h b).2]
  exact ⟨b.val, extension S (h b).1.flip (dense _) (et.base (pb.isPullback ..).flip)
    (fin.base (pb.isPullback ..).flip) r (fun _ => rfl) c, q b, (h b).1.w.symm,c⟩

omit [AffineSpreadLaw] [Gates] in
private lemma qcqs (h : QcSepScheme X) : QcqsScheme X where
  compact := h.compact
  quasiSeparated := h.separated.quasiSeparated

variable [SpreadProper]

lemma torsor (S : TorsorCover G X) (lim : s.IsAffineLimit i)
    (qc : ∀ a, QcSepScheme (s.obj a))
    (dense : ∀ a, DenseRange (ptMap (i a))) :
    ∃ b T, TMap S T (i b) := by
  have fp : FinitePresentation S.π :=
    ⟨S.etale.smooth.locallyFinitePresentation, S.finite.finiteType.quasiCompact,
     S.finite.proper.separated.quasiSeparated⟩
  obtain ⟨a,Y,j,p,sq,_,et,prop,aff⟩ := AffineSpreadLaw.descend lim fp
    (AffineSpreadLaw.etale.and (SpreadProper.proper.and AffineSpreadLaw.affine))
    ⟨S.etale,S.finite.proper,S.finite.affine⟩
  have := qc a
  have := qcqs (.of_base et.smooth.representable prop.finiteType.quasiCompact prop.separated)
  exact extend S lim dense sq et (prop.finiteMap aff)


open Var

theorem stage {K : Type} [Field K] (V : Var K) (S : TorsorCover G V.obj.left) :
    ∃ (R : Stage K) (W : Var R) (b : W.BaseOver R.inc V) (T : TorsorCover G W.obj.left),
      TMap S T b.top := by
  obtain ⟨A,Y,j,p,sq,_,hs,hp⟩ := AffineSpreadLaw.descend Stage.limit V.fp
    (AffineSpreadLaw.smooth.and SpreadProper.proper) ⟨V.smooth,V.proper⟩
  let U : Var A := ⟨Over.mk p,hs,hp⟩
  have : QcqsScheme Y := qcqs U.qcSep
  have := tail A
  obtain ⟨q,l,h⟩ := Stage.limit.exists_baseChange sq.flip
  have ok (b : Set.Ici A) :=
    U.base_ok (pb.isPullback (sp (Stage.up b.property)) U.obj.hom).flip
  let W (b : Set.Ici A) : Var b.val := ⟨.mk _,(ok b).1,(ok b).2⟩
  obtain ⟨b,T,hT⟩ := torsor S l (fun b => (W b).qcSep) (fun b =>
    dense_smooth (ok b).1 (h b).1.flip (dense_sp b.val.inc Subtype.val_injective))
  exact ⟨b.val,W b,⟨q b,(h b).1.flip⟩,T,hT⟩

end Spread
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Span

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes

/-!
# From strict spans to framewise arrows

We factor the arrows of a span through restriction to a common frame, using
saturation and the shrinking-envelope property. Then interleaving gives isos.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open Filter Topology
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}
  {A B : ETape P L} {m : Map R R} {I J : R.Bundle}

/-- Same-frame arrows give a span by postcomposing with restrictions. -/
@[expose] def Factors (g : Span t m I J A B)
    (f : ∀ X : t.Frame L,
      Mor ((plus P m J A).S X 0).obj ((plus P m I B).S X 0).obj) : Prop :=
  ∀ {X Y}, Inside X Y → f X ≫ₐ (plus P m I B).res Y X 0 = g X Y

namespace Span.Good

variable (hL : 2 * t.L ≤ L)
  (hA : (plus P m J A).Valid) (hB : (plus P m I B).Valid)
  {g : Span t m I J A B} (hg : g.Good)

include hg hA in
private theorem same {X Y Z} (hy : Inside X Y) (hz : Inside X Z) (h : Y ≤ Z) :
    g X Y ≫ₐ (plus P m I B).res Z Y 0 = g X Z := by
  rw [hg.res hy hz le_rfl h, hA.res_self, Mor.aid_seq]

include hg hA hB hL

private theorem lift {X Y} (h : Inside X Y) :
    ∃ f, f ≫ₐ (plus P m I B).res Y X 0 = g X Y := by
  let T := plus P m I B
  let S := plus P m J A
  have sat := hB.res_sat 0 h.le
  apply sat.monic.exists_lift
  let range (Z : t.Frame L) := (T.resG Y Z 0).range
  let W := ((S.S X 0).map (T.S Y 0) (g X Y)).range
  rw [((T.S X 0).isSat_range (T.S Y 0) sat).le_iff, (S.S X 0).fiber_range]
  change W ≤ range X
  -- Both cuts live in the ranges of every intermediate restriction.
  have hle (Z) (xz : Inside X Z) (zy : Inside Z Y) : range X ⊔ W ≤ range Z := by
    apply sup_le
    · unfold range ETape.resG
      rw [← hB.res_res 0 zy.le xz.le, Bundle.map_seq _ (T.S Z 0)]
      apply Mor.range_seq_le
    · unfold W
      rw [← hg.same hA xz h zy.le, Bundle.map_seq _ (T.S Z 0)]
      apply Mor.range_seq_le
  have rank (Z) (zy : Inside Z Y) : rk (range Z) = T.mult * Z.val.mass := by
    rw [← hB.rankS Z 0]
    exact (len R.G).rk_monic
      (((T.S Z 0).monic_map_iff ..).mpr (hB.res_sat 0 zy.le).monic)
  have he : range X = range X ⊔ W := by
    apply eq_of_le_of_rk_ge le_sup_left
    rw [rank _ h]
    obtain ⟨l, hl, hx, hy, hm⟩ := expansion_net hL X
    apply ge_of_tendsto (hm.const_mul _)
    filter_upwards [hx, hy Y h] with Z xz zy
    exact (rk_mono (hle Z xz zy)).trans_eq (rank Z zy)
  rw [he]
  exact le_sup_right

theorem factors : ∃ f, Factors g f := by
  suffices ∀ X, ∃ f, ∀ {Y}, Inside X Y →
      f ≫ₐ (plus P m I B).res Y X 0 = g X Y by
    choose f hf using this
    exact ⟨f, fun {X} => hf X⟩
  intro X
  obtain ⟨Y, hy⟩ := exists_expansion hL X
  obtain ⟨f, hf⟩ := hg.lift hL hA hB hy
  refine ⟨f, ?_⟩
  intro Z hz
  obtain ⟨U, hu, uy, uz⟩ := common_inside hL hy hz
  obtain ⟨k, hk⟩ := hg.lift hL hA hB hu
  have hh {V} (hv : Inside X V) (uv : Inside U V) :
      k ≫ₐ (plus P m I B).res V X 0 = g X V := by
    rw [← hB.res_res 0 uv.le hu.le, ← Mor.seq_assoc, hk, hg.same hA hu hv uv.le]
  have hfk : f = k :=
    (hB.res_sat 0 hy.le).monic.cancel.mp (hf.trans (hh hy uy).symm)
  rw [hfk, hh hz uz]

end Span.Good

namespace Factors

variable (hL : 2 * t.L ≤ L)
  (hA : (plus P m J A).Valid) (hB : (plus P m I B).Valid)
  {g : Span t m I J A B} {g' : Span t m J I B A}

include hL hB

theorem res (hg : g.Good) {f} (hf : Factors g f) {X Y : t.Frame L} (h : X ≤ Y) :
    f X ≫ₐ (plus P m I B).res Y X 0 =
      (plus P m J A).res Y X 0 ≫ₐ f Y := by
  obtain ⟨Z, hz⟩ := exists_expansion hL Y
  apply (hB.res_sat 0 hz.le).monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, hB.res_res 0 hz.le h, hf (hz.left h), hf hz,
    ← hg.res (hz.left h) hz h le_rfl, hB.res_self, Mor.seq_aid]

include hA

omit hB in
theorem comp (hg' : g'.Good) {f f'} (hf : Factors g f) (hf' : Factors g' f')
    (hr : g.Interleave g') (X) :
    f X ≫ₐ f' X = aid _ := by
  obtain ⟨Y, hy⟩ := exists_expansion hL X
  obtain ⟨Z, hz⟩ := exists_expansion hL Y
  apply (hA.res_sat 0 (hy.trans hz).le).monic.cancel.mp
  rw [Mor.aid_seq, Mor.seq_assoc, ← hA.res_res 0 hz.le hy.le,
    ← Mor.seq_assoc (f' X), hf'.res hL hA hg' hy.le, Mor.seq_assoc, hf' hz,
    ← Mor.seq_assoc, hf hy, hr hy hz, hA.res_res 0 hz.le hy.le]

end Factors

private lemma left_cancel {X Y : R.Bundle} {f : Mor X.obj Y.obj} {g : Mor Y.obj X.obj}
    (h : X.rank = Y.rank) (hg : f ≫ₐ g = aid _) : g ≫ₐ f = aid _ := by
  have e : X.map Y f ≫ₐ Y.map X g = aid _ := by rw [Bundle.map_seq_map, hg]; simp
  have me : (X.map Y f ≫ₐ Y.map X g).Monic := by
    rw [e]
    exact (IsoA.refl _).hom_monic
  have ep := (len_faithful _).epic_of_rk (((len _).rk_monic me.of_seq).trans h)
  apply Y.map_injective Y
  apply ep.cancel.mp
  rw [Bundle.map_seq _ X, ← Mor.seq_assoc, e]; simp

/-- A span admitting an interleaving partner is induced by a family of isomorphisms. -/
theorem Span.exists_swap (hL : 2 * t.L ≤ L)
    (hA : (plus P m J A).Valid) (hB : (plus P m I B).Valid)
    (hm : (plus P m J A).mult = (plus P m I B).mult)
    {g : Span t m I J A B} {g' : Span t m J I B A}
    (hg : g.Good) (hg' : g'.Good) (hr : g.Interleave g') :
    ∃ s : Swap P m t I J A B,
      Factors g (fun X => (s X).hom) ∧ Factors g' (fun X => (s X).inv) := by
  obtain ⟨f, hf⟩ := hg.factors hL hA hB
  obtain ⟨f', hf'⟩ := hg'.factors hL hB hA
  have c := hf.comp hL hA hg' hf' hr
  refine ⟨fun X => ⟨_, _, c X, left_cancel ?_ (c X)⟩, hf, hf'⟩
  rw [hA.rankS, hB.rankS, hm]

private theorem cross_square (hA : A.Valid)
    {X Y U V : t.Frame L} {p i a b}
    (h : Cross p i X.val Y.val a b) (h' : Cross p i U.val V.val a b)
    (hx : Inside X U) (hy : Inside Y V) :
    A.cross p X Y 0 a b ≫ₐ (P.reduce p a b).map (A.res U X 0) =
      (P.reduce p a b).map (A.res V Y 0) ≫ₐ A.cross p U V 0 a b := by
  obtain ⟨q, hq⟩ := exists_ne p
  exact congrFun
    (((hA.crosses_cross h).comp (hA.crosses_res hx.le p a b)).unique
      ((hA.crosses_res hy.le p a b).comp (hA.crosses_cross h'))
      (hA.lane_good (hA.coprime hq) _) (hA.lane_good (hA.coprime hq) _) h.le) 0

theorem Factors.cross (hL : 2 * t.L ≤ L) (hB : (plus P m I B).Valid)
    {g : Span t m I J A B} (hg : g.Good) {f} (hf : Factors g f)
    {X Y : t.Frame L} {p i a b} (h : Cross p i X.val Y.val a b) :
    (P.reduce p a b).map (f Y) ≫ₐ (plus P m I B).cross p X Y 0 a b =
      (plus P m J A).cross p X Y 0 a b ≫ₐ (P.reduce p a b).map (f X) := by
  obtain ⟨U, V, hu, hv, h'⟩ := expand_cross hL h
  have hmono : ((P.reduce p a b).map ((plus P m I B).res U X 0)).Monic :=
    hB.resR_monic p hu.le 0 a b
  apply hmono.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, hf hu, cross_square hB h h' hu hv,
    ← Mor.seq_assoc, ← AF.map_seq, hf hv, hg.cross hv hu h h']

theorem Factors.natural (hL : 2 * t.L ≤ L)
    {A' : ETape P L} {I' : R.Bundle} (hB : (plus P m I' B).Valid)
    {g : Span t m I J A B} {g' : Span t m I' J A' B} {f f'}
    (hf : Factors g f) (hf' : Factors g' f')
    (k : Mor I.obj I'.obj) (X : t.Frame L)
    (u : Mor ((plus P m J A).S X 0).obj ((plus P m J A').S X 0).obj)
    (h : ∀ {Y}, Inside X Y →
      g X Y ≫ₐ k ▷ₐ m.c (B.S Y 0).obj = u ≫ₐ g' X Y) :
    f X ≫ₐ k ▷ₐ m.c (B.S X 0).obj = u ≫ₐ f' X := by
  obtain ⟨Y, hy⟩ := exists_expansion hL X
  have sq :
      k ▷ₐ m.c (B.S X 0).obj ≫ₐ (plus P m I' B).res Y X 0 =
      (plus P m I B).res Y X 0 ≫ₐ k ▷ₐ m.c (B.S Y 0).obj :=
    (wr_seq_wl k (m.c.map (B.res Y X 0))).trans (wl_seq_wr _ _).symm
  apply (hB.res_sat 0 hy.le).monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, hf' hy, sq, ← Mor.seq_assoc, hf hy, h hy]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

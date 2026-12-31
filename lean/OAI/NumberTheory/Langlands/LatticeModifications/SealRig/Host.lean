module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
public import OAI.NumberTheory.Langlands.DG.SeqTri
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.Post

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Negative

lemma high_shift {S : DGCat.{0}} [Stable S] {P : Price S.triCat}
    {X : S.Obj} {c} (h : P.High c X) {n : ℤ} (hn : 0 ≤ n) :
    P.High c (S.shift X n).obj := by
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction i with
  | zero => exact P.high_iso h (S.shift X 0).isoZero
  | succ i ih =>
    rw [Int.natCast_succ]
    exact P.high_shift ((S.shift X i).step _) (ih (by omega)) (by linarith)

lemma zero_transfer {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y Z W : C} (i : X ≅ Z) (j : Y ≅ W) (h : ∀ f : X ⟶ Y, f = 0) (f : Z ⟶ W) : f = 0 := by
  rw [← cancel_epi i.hom, ← cancel_mono j.inv,comp_zero,zero_comp]
  exact h _

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {F G : Enh s.S D} {n : ℤ}

lemma echo_shift (a : s.Echo m F) (t : (s.S ⇉ D).Shift F n) :
    s.Echo m t.obj where
  up u i x h k :=
    ((t.map (x.pre D)).stable_iff seq.stable_isNull).mpr (a.up u i x h k)
  down d i x h k :=
    ((t.map (x.pre D)).stable_iff twr.stable_isNull).mpr (a.down d i x h k)

lemma orth_shift (o : s.Orth F G) (t : (s.S ⇉ D).Shift F n) (hn : 0 ≤ n) :
    s.Orth t.obj G := by
  intro i p X Y h k
  let r := t.map (vert (K := s.S.bar) D X)
  let e : F.ob (s.S.shift X n).obj ≅ t.obj.ob X :=
    (F.shiftIso n).app X ≪≫ (D.shift _ _).iso r
  exact zero_transfer e (.refl _) (o i (high_shift h hn) k)

/-- The full-faithfulness clause extends to cohomology in the whole space range. -/
theorem negative (z : s.Spec m) (a : s.Echo m F) (b : s.Echo m G) (o : s.Orth F G)
    (hn : n ≤ 0) :
    Function.Bijective ((@(s.gen.pre D).map F G).homology n) := by
  let t := (s.S ⇉ D).shift F (-n)
  exact bijective_transfer (t.source G).toEquiv ((t.map (s.gen.pre D)).source _).toEquiv
    (t.map_source G (s.gen.pre D))
    (z.bijective (echo_shift a t) b (orth_shift o t (by omega)))

end Negative

section Host

variable {B : SealBase} {D : DGCat.{0}} [Stable D]

/-- An extension target with a detector display to the tester. -/
structure Host (B : SealBase) (m : Seal.Mode) (p : Enh D B.T)
    (Q : B.I → Price D.triCat) : Prop where
  conservative : p.h.ReflectsIsomorphisms
  display (i : B.I) : (Q i).Display (B.price i) p.h
  complete (i : B.I) : m.Complete (Q i)

/-- Displays all prices. -/
def Displays (s : Seal B) (F : Enh s.S D) (Q : B.I → Price D.triCat) : Prop :=
  ∀ i, (s.price i).Display (Q i) F.h

/-- Extension over the tests (in particular compatibility of isomorphisms in
the enhanced generator diagram category). -/
structure Extends (s : Seal B) (p : Enh D B.T) (y : Diag B.K D)
    (a : p.comp y ≅ s.test.comp s.gen) (F : Enh s.S D) where
  seed : F.comp s.gen ≅ y
  over : p.comp F ≅ s.test
  compatibility :
    (s.restrict B.T).map over.hom = (eqToIso (p.comp_assoc F s.gen) ≪≫
      (p.post B.K).h.mapIso seed ≪≫ a).hom

end Host

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig

module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe
public import OAI.NumberTheory.Langlands.Price.PullDisplay
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.Shape.TensorUnitDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Furnish

variable {S : DGCat.{0}}

/-- Lifting against one edge-cell. -/
def ReadyAt {T : DGCat.{0}} (p : Enh S T) {K L : Shape}
    (k : K.Hom L) (A : Diag L T → Prop) : Prop :=
  ∀ x : Diag K S, ∃ x', Nonempty (x' ≅ x) ∧
    ∀ y, A y → (k.pull T).obj y = p.comp x' →
      ∃ z, (k.pull S).obj z = x' ∧ A (p.comp z)

/-- Lifting against all tiles. -/
def Furnish (B : SealBase) (m : Seal.Mode) (p : Enh S B.T) : Prop :=
  ∀ t : Tile B.I m, ReadyAt p t.incl (Allow B.price t)

end Furnish

section Conservative

variable {K : Shape} {S T : DGCat.{0}} {p : Enh S T}

lemma marks_reflect (M : K.Marks) (h : ReadyAt p M.incl (fun _ => True))
    {x : Diag K S} (e : M.Holds (p.comp x)) : M.Holds x := by
  obtain ⟨y,⟨i⟩,u⟩ := h x
  have hy : M.Holds (p.comp y) := e.of_iso ((p.post K).h.mapIso i.symm)
  obtain ⟨z,hz,_⟩ := u (M.promote _ hy) trivial (M.pull_promote _ hy)
  intro _ _
  exact Shape.Marks.Holds.of_iso (M.holds z) (eqToIso hz ≪≫ i)

lemma arr_comp (p : Enh S T) (x : Diag arrow S) :
    (p.comp x).arr = p.h.map x.arr :=
  p.comp_arm x _

lemma reflect (h : ReadyAt p Invert.marks.incl (fun _ => True))
    {X Y : S.Obj} (f : X ⟶ Y) (i : IsIso (p.h.map f)) : IsIso f := by
  rw [← arrow.mk_arr f, ← Invert.holds]
  apply marks_reflect _ h
  rw [Invert.holds,arr_comp,arrow.mk_arr]
  exact i

theorem Furnish.conservative {B : SealBase} {m} {q : Enh S B.T} (h : Furnish B m q) :
    q.h.ReflectsIsomorphisms :=
  ⟨@fun _ _ f i => reflect (p := q) (h .mark) f i⟩

end Conservative

section Cuts

open Shape

variable {S T : DGCat.{0}} [Stable S] [Stable T] {p : Enh S T}
variable {P : Price T.triCat} {c : ℝ}

lemma cut_low {x : Diag arrow T} (h : Cut P c x)
    {Z : T.Obj} {g : x.ob true ⟶ Z} (t : T.triCat.tri x.arr g) : P.Low c Z := by
  obtain ⟨_,_,s,low⟩ := h.2
  obtain ⟨e,_⟩ := TriCat.tri.cone_iso s t
  exact P.low_iso low e

lemma cut_low_map {x : Diag arrow S} (h : Cut P c (p.comp x))
    {Z : S.Obj} {g : x.ob true ⟶ Z} (t : S.triCat.tri x.arr g) : P.Low c (p.ob Z) := by
  apply cut_low h (g := p.h.map g)
  rw [arr_comp]
  exact p.exact t

lemma cut_reflect {Q : Price S.triCat} (d : Q.Display P p.h)
    {x : Diag arrow S} (h : Cut P c (p.comp x)) : Cut Q c x := by
  obtain ⟨Z,g,t⟩ := S.triCat.cone x.arr
  exact ⟨d.high_iff.mp h.1,Z,g,t,d.low_iff.mp (cut_low_map h t)⟩

lemma has_cut (P : Price T.triCat) (c : ℝ) (Y : T.Obj) :
    ∃ x, Cut P c x ∧ x.ob true = Y := by
  have h := P.cut c Y
  obtain ⟨f,g,t⟩ := h.ext
  exact ⟨arrow.mk f,⟨h.high,_,g,by rw [arrow.mk_arr]; exact t, h.low⟩,rfl⟩

lemma lift_cut
    (h : ReadyAt p (one.atVertex (K := arrow) true) (Cut P c)) (Y : S.Obj) :
    ∃ X Z, P.High c (p.ob X) ∧ P.Low c (p.ob Z) ∧ S.triCat.ext X Y Z := by
  obtain ⟨a,⟨e⟩,u⟩ := h (one.obj Y)
  obtain ⟨x,k,b⟩ := has_cut P c (p.ob (a.ob one.v))
  obtain ⟨w,v,k⟩ := u x k (one.ext b)
  let j : w.ob true ≅ Y := (one.projection S).h.mapIso (eqToIso v ≪≫ e)
  obtain ⟨Z,g,t⟩ := S.triCat.cone w.arr
  exact ⟨_,_,k.1,cut_low_map k t,t.ext.of_iso (.refl _) j (.refl _)⟩

theorem Furnish.restricts {B : SealBase} {m} {p : Enh S B.T} (h : Furnish B m p) (i : B.I) :
    (B.price i).Restricts (C := S.triCat) p.h := by
  have := h.conservative
  exact Price.restricts_of_cut p.exact fun c => lift_cut (h (.cut i c))

theorem Furnish.prices {B : SealBase} {m} {p : Enh S B.T} (h : Furnish B m p) :
    ∃ Q : B.I → Price S.triCat, ∀ i, (Q i).Display (B.price i) p.h :=
  ⟨_,fun i => (h.restricts i).display⟩

end Cuts

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig

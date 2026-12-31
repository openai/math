module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.GermFamily.Assemble
public import OAI.NumberTheory.Langlands.DG.GermFamily.Stable
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull
public import Mathlib.CategoryTheory.Limits.IsLimit

/-! # Compactness along hull chains -/

@[expose] public section

noncomputable section

/-!
The proof uses a germ detector. Lift the compatible family of diagrams to the
germ via assembly; extend to the final hull; compare with the diagonal in an
ambient germ category by the final hull universal property. Test a countable
free quiver and use countable completeness to transfer its lift to stages.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Compact

open CategoryTheory Limits DG Filter

variable {K : Shape} {C D : DGCat.{0}}

/-- Weak hull universal property. -/
structure Universal (x : Diag K C) : Prop where
  extend {D : DGCat.{0}} [Stable D] (d : Diag K D) :
    ∃ F : Enh C D, F.comp x = d
  compare {D : DGCat.{0}} [Stable D] (F G : Enh C D) :
    F.comp x = G.comp x → Nonempty (F ≅ G)

/-- Strictify a factorization. Only the comparison on H⁰ will be needed. -/
structure StrictWitness (F : Enh C D) (d : Diag K D) where
  R : DGCat.{0}
  [stable : Stable R]
  p : Strict R D
  q : R.Obj ⥤ C.Obj
  comm : q ⋙ F.h ≅ p.h
  lift : Diag K R
  eqn : (p.post K).obj lift = d

attribute [instance] StrictWitness.stable

open GermFamily

variable {I : Type} [Preorder I] {L : I ⥤ Shape}

theorem bar {N : Shape} (d : Diag K D) (r : N ⟶ K) : (along r d).barMap = r ≫ d.barMap :=
  r.pull_barMap d


theorem glue (c : Cocone L) (hc : IsColimit c) (x : ∀ i, Diag (L.obj i) D)
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), along (L.map f) (x j) = x i) :
    ∃ d : Diag c.pt D, ∀ i, along (c.ι.app i) d = x i := by
  let b : Cocone L := Cocone.mk D.bar {
    app i := (x i).barMap
    naturality i j f := by
      exact (bar _ _).symm.trans ((congrArg _ (h f)).trans (@Category.comp_id Shape _ (L.obj i) D.bar _).symm)
  }
  refine ⟨along (hc.desc b) D.eta, fun i => ?_⟩
  erw [← along_comp,hc.fac]
  exact (x i).pull_eta

theorem glue_unique (c : Cocone L) (hc : IsColimit c) (d d' : Diag c.pt D)
    (h : ∀ i, along (c.ι.app i) d = along (c.ι.app i) d') : d = d' :=
  DGCat.Obj.barMap_injective <| hc.hom_ext fun i => by erw [← bar,← bar,h]

variable {a b : Type} [Countable a] [Countable b] {l r : b → a}

theorem transfer (s : GermFamily) [Preorder s.I] [CountableInterFilter s.l]
    [∀ i, Stable (s.C i)] {L : s.I ⥤ Shape}
    [∀ i j, Nonempty (Diag (L.obj i) (s.C j))]
    (tails : ∀ i, ∀ᶠ j in s.l, i ≤ j)
    (c : Cocone L) (hc : IsColimit c)
    [Stable D] (d : Diag c.pt D) (h : Universal d)

    (x : ∀ i, Diag (L.obj i) (s.C i))
    (f : ∀ i, Strict (s.C i) D)
    (hf : ∀ i, forward (f i) (x i) = along (c.ι.app i) d)
    (y : Thread l r D.Obj) : ∀ᶠ i in s.l, y.Lifts (f i).h := by
  obtain ⟨z,hz⟩ := glue c hc (s.assembled L x) (fun _ _ => s.along_assembled L x tails)
  have w : forward (s.act f) z = forward (s.diagonal D) d := by
    refine glue_unique c hc _ _ fun i => ?_
    erw [← forward_along,← forward_along,hz]
    refine s.forward_assembled L x tails f _ ?_ hf i
    intro _ _ e
    erw [← along_comp,c.w]
  obtain ⟨g,rfl⟩ := h.extend z
  let : ∀ i, Stable ((s.cst D).C i) := fun _ => inferInstanceAs (Stable D)
  obtain ⟨e⟩ := h.compare ((s.act f).enh.comp g) (s.diagonal D).enh
    (by rw [DGCat.Obj.comp_assoc,Strict.enh_comp,Strict.enh_comp]; exact w)
  have nat : g.h ⋙ (s.act f).h ≅ (s.diagonal D).h := by
    rw [← (s.act f).enh_h, ← (s.diagonal D).enh_h, ← DGCat.Obj.comp_h]
    exact isoH e
  exact s.transfer_const f y ⟨y.map g.h,Thread.of_nat nat y⟩

variable (diags : ∀ {C : DGCat.{0}}, Stable C → ∀ K, Nonempty (Diag K C))
  {M : I → DGCat.{0}} {t : Filter I} [CountableInterFilter t]
  (tails : ∀ i, ∀ᶠ j in t, i ≤ j)
  (c : Cocone L) (hc : IsColimit c)
  [Stable D] (d : Diag c.pt D) (h : Universal d)
  (F : ∀ i, Enh (M i) D)
  (u : ∀ i, StrictWitness (F i) (along (c.ι.app i) d))

include diags tails hc h u in
theorem threads (y : Thread l r D.Obj) : ∀ᶠ i in t, y.Lifts (F i).h := by
  let s : GermFamily := ⟨I,t,fun i => (u i).R⟩
  let : Preorder s.I := inferInstanceAs (Preorder I)
  let : CountableInterFilter s.l := inferInstanceAs (CountableInterFilter t)
  let : ∀ i, Stable (s.C i) := fun i => (u i).stable
  let : ∀ i j, Nonempty (Diag (L.obj i) (s.C j)) := fun _ _ => diags (by infer_instance) _
  refine (transfer s tails c hc d h (fun i => (u i).lift) (fun i => (u i).p)
    (fun i => (u i).eqn) y).mono ?_
  rintro i ⟨z,w⟩
  exact ⟨z.map _,(Thread.of_nat (u i).comm z).trans w⟩

variable (G : Graph) (x : Diag G.shape D)

abbrev Edges : Type := Σ i j, G.edge i j

def thread : Thread (fun e : Edges G => e.1) (fun e => e.2.1) D.Obj where
  obj := x.ob
  edge e := x.arm (G.arrow_gen e.2.2)


omit [Stable D] in
theorem diag_lift (P : Enh C D) (k : (thread G x).Lifts P.h) :
    ∃ y, Nonempty (P.comp y ≅ x) := by
  obtain ⟨z,i,e⟩ := k
  let a {p q} (f : G.edge p q) := z.edge ⟨p,q,f⟩
  refine ⟨G.ofArms z.obj a,?_⟩
  have n {p q} (f : G.edge p q) :
      (P.comp (G.ofArms z.obj a)).arm (G.arrow_gen f) ≫ (i _).hom =
        (i _).hom ≫ x.arm (G.arrow_gen f) := by
    rw [DGCat.Obj.comp_arm,G.ofArms_arm]
    exact e ⟨_,_,f⟩
  obtain ⟨r,_⟩ := G.full_iso (X := P.comp (G.ofArms z.obj a)) (Y := x) i n
  exact ⟨r⟩

include diags tails hc h u in
theorem diagrams [Countable G.Obj] [Countable (Edges G)] :
    ∀ᶠ i in t, ∃ y, Nonempty ((F i).comp y ≅ x) :=
  (threads diags tails c hc d h F u (thread G x)).mono fun _ => diag_lift _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Compact

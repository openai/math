module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Portrait
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.ChartBuild.Cover
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-! Subpieces cut out by conditions on the framed objects. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open Langlands

open Langlands.AG Space _root_.CategoryTheory

section
variable {k : Type} [Field k] {X Y : Space k} {n : ℕ} [Fact n.Prime] [CharP k n] [PerfectRing k n]
variable {U : Space k}

/-- A perfect closed subspace of `X`, realizing the predicate `P` after pullback. -/
structure Realizes (n : ℕ) [Fact n.Prime] [CharP k n] [PerfectRing k n]
    (f : U ⟶ X) (P : ∀ {A}, U A → Prop) (s : Subsp X) : Prop where
  closed : ClosedImm s.ι
  perfect : IsPerfect n s.space
  mem {A} (u : U A) : s.mem (f.app u) ↔ P u

def Realizable (n : ℕ) [Fact n.Prime] [CharP k n] [PerfectRing k n]
    (f : U ⟶ X) (P : ∀ {A}, U A → Prop) : Prop :=
  ∃ s, Realizes n f P s

namespace Realizable

variable {f : U ⟶ X} {P Q : ∀ {A}, U A → Prop}

lemma congr (h : Realizable n f P) (e : ∀ {A} (u : U A), P u ↔ Q u) :
    Realizable n f Q := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,h.closed,h.perfect,fun u ↦ (h.mem u).trans (e u)⟩

variable [IsPerfect n X]

lemma top : Realizable n f (fun _ ↦ True) := by
  let s : Subsp X := ⟨fun _ ↦ True,fun _ _ _ ↦ trivial⟩
  have h : IsPullback s.ι s.ι (𝟙 X) (𝟙 X) :=
    isPullback_of_app rfl (fun _ _ _ e _ ↦ Subtype.ext e)
      (fun _ x _ e ↦ ⟨⟨x,trivial⟩,rfl,e⟩)
  exact ⟨s,(ClosedImm.of_isIso _).base h,h.isPerfect _,fun _ ↦ Iff.rfl⟩

lemma pair (h : Realizable n f P) (i : Realizable n f Q) :
    Realizable n f (fun u ↦ P u ∧ Q u) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,i⟩ := i
  let r : Subsp X :=
    ⟨fun x ↦ s.mem x ∧ t.mem x,fun φ _ hx ↦ ⟨s.map φ hx.1,t.map φ hx.2⟩⟩
  have sq : IsPullback (s.lift r.ι fun x ↦ x.2.1) (t.lift r.ι fun x ↦ x.2.2) s.ι t.ι :=
    isPullback_of_app rfl (fun _ _ _ e _ ↦ Subtype.ext (congrArg s.ι.app e)) (by
      rintro _ ⟨x,hx⟩ ⟨y,hy⟩ (rfl : x = y)
      exact ⟨⟨x,hx,hy⟩,rfl,rfl⟩)
  have := h.perfect
  have := i.perfect
  exact ⟨r,(h.closed.base sq).comp i.closed,sq.isPerfect _,
    fun _ ↦ and_congr (h.mem _) (i.mem _)⟩

lemma every {ι : Type} [Finite ι] {P : ι → ∀ {A}, U A → Prop}
    (h : ∀ i, Realizable n f (P i)) : Realizable n f (fun x ↦ ∀ i, P i x) := by
  classical
  have := Fintype.ofFinite ι
  have goal (s : Finset ι) : Realizable n f (fun x ↦ ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty => exact top.congr fun _ ↦ by simp
    | insert i s _ ih => exact ((h i).pair ih).congr fun _ ↦ by simp
  exact (goal Finset.univ).congr fun _ ↦ by simp

end Realizable

lemma neat [QcSepScheme X] {i : Y ⟶ X} (h : ClosedImm i) : QcSepScheme Y :=
  QcSepScheme.of_base h.affine.representable h.affine.quasiCompact h.affine.separated

lemma pane {f : U ⟶ X} (s : Subsp X) (h : ZarSurj f) :
    ZarSurj (s.preimageMap f) := by
  intro A x
  refine (h (s.ι.app x)).mono ?_
  rintro B φ ⟨u,hu⟩
  exact ⟨⟨u,show s.mem (f.app u) from hu.symm ▸ s.map φ x.2⟩,Subtype.ext hu⟩

private lemma inclusion {s t : Subsp X} (h : ∃ l, l ≫ t.ι = s.ι) : s ≤ t := by
  obtain ⟨l,el⟩ := h
  intro A x hx
  let w := l.app ⟨x,hx⟩
  have eq : w.val = x := congrArg (fun g : s.space ⟶ X ↦ g.app ⟨x,hx⟩) el
  rw [← eq]
  exact w.2

lemma Realizes.le [QcSepScheme X]
    {f : U ⟶ X} {P Q : ∀ {A}, U A → Prop} {s t : Subsp X}
    (hs : Realizes n f P s) (ht : Realizes n f Q t)
    (sur : ZarSurj f) (e : ∀ {A} (u : U A), P u → Q u) : s ≤ t := by
  have := neat ht.closed
  let p := s.preimageMap f
  have ps := pane s sur
  obtain ⟨l,hl⟩ := ps.exists_desc (t.lift (p ≫ s.ι)
    (fun u ↦ (ht.mem _).mpr (e _ ((hs.mem _).mp u.2))))
    (fun _ _ h ↦ Subtype.ext (congrArg s.ι.app h))
  exact inclusion ⟨l,ps.hom_ext (by rw [← Category.assoc,hl]; rfl)⟩

lemma House.charted [AmpleAPI] (n : ℕ) [Fact n.Prime] [CharP k n] [PerfectRing k n]
    (h : House X) : Charted X := by
  have := h.qcSep
  refine ChartBuild.of_charts n inferInstance h.qcSep.separated.diagonal.immersion h.qcSep.compact ?_
  intro x
  obtain ⟨U,i,o,m,g⟩ := h.localPQP x
  exact ⟨_,i,⟨g,o.etale⟩,m⟩

lemma House.sub [ChartedAPI k] [AmpleAPI] (h : House X) {s : Subsp X}
    (c : ClosedImm s.ι) (p : IsPerfect n s.space) : House s.space := by
  have := h.qcSep
  have := neat c
  have eq : s = X.red (Set.range (ptMap s.ι)) :=
    le_antisymm
      (inclusion ((PerfectLocal.reduced n).exists_red_lift _ (by rfl)))
      (inclusion (c.exists_lift (reduced_red _) _ (by rw [range_red])))
  have w := (h.charted n).red_proper c.pt.isClosed_range
  rw [← eq] at w
  refine ⟨neat c,c.universallyClosed.comp h.closed,fun x ↦ ?_⟩
  obtain ⟨V,i,o,m,t⟩ := h.localPQP (ptMap s.ι x)
  have sq := pb.isPullback s.ι i
  exact ⟨_,_,o.pb_fst _,sq.range_ptMap.symm ▸ m,(w.base sq).rep.domain t⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.MistOps
public import OAI.NumberTheory.Langlands.BUP.Gather
import OAI.NumberTheory.Langlands.PairGather
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Fog scopes: component calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Gauge DG _root_.CategoryTheory Limits Filter
open scoped Ac

variable {s : Format} {I : Type} {g : Gauge I}
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}
  {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
  [Serre.Available.{0}]

namespace Collect

variable {F G : ∀ i, AF (C i).triCat.ac (E i)} {V W : AF (g.world P).ac (g.space E)}
  (v : Collect g P F V)

def gather (v : Collect g P F V) : (g.fog P).Gather (g.mist E) F :=
  ⟨V,fun _ => trivial,v.app,v.natural⟩

lemma map (X Y : g.Air P) (f : ∀ i, X.1 i ⟶ Y.1 i) :
    V.onTri (X.map Y f) ≫ₐ (v.app Y).hom =
      (v.app X).hom ≫ₐ g.arrow (fun i => (F i).onTri (f i)) := by
  rw [Air.map,v.natural]
  refine congrArg (_ ≫ₐ ·) (g.arrow_congr ?_)
  intro i; rw [BUP.eval_hom]; rfl


include v in
lemma cost (X : g.Air P) :
    g.cost E (V.sample X.z) = g.bar (fun i => len _ ((F i).sample (X.1 i))) :=
  (g.cost E).iso (v.app X)

variable [BUP.Law]

def watch (X : g.Air P) (j : ℤ) :
    IsoA (obs V X.z j) (g.obj fun i => obs (F i) (X.1 i) j) :=
  (V.sampleIso (X.shift_iso j).some.symm).trans (v.app (X.shift j))

include v in
lemma cost_obs (X : g.Air P) (j : ℤ) :
    g.cost E (obs V X.z j) = g.bar (fun i => len _ (obs (F i) (X.1 i) j)) :=
  (g.cost E).iso (v.watch X j)

lemma carries (w : Collect g P G W) (α : ∀ i, AT (F i) (G i)) :
    ∃ t : AT V W, ∀ X : g.Air P,
      t.app _ ≫ₐ (w.app X).hom =
        (v.app X).hom ≫ₐ g.arrow (fun i => (α i).app ((C i).triCat.pack (X.1 i))) :=
  (g.clear P).valid.carries v.gather w.gather α

lemma exists_collector {k : ℝ} (c : ∀ i, (F i).Cohom)
    (h : ∀ i X, len _ ((F i).sample X) ≤ k * (P i).mass X) :
    ∃ V, V.Cohom ∧ Nonempty (Collect g P F V) := by
  have vanish (X : g.Air P) (z : IsZero X.z) :
      IsZeroA (g.obj fun i => (F i).sample (X.1 i)) := by
    rw [g.isZero_obj]
    apply le_antisymm _ (g.nonneg fun _ => (len _).nonneg _)
    refine (g.le fun i => h i _).trans ?_
    rw [bar_mul,X.isZero.mp z, mul_zero]
  obtain ⟨v,m⟩ := (g.clear P).valid.gather (P := g.mist E) c (fun _ => trivial) vanish
  exact ⟨_,m, ⟨⟨v.app,v.natural⟩⟩⟩

end Collect

namespace Scope

variable [BUP.Law] {R : ∀ i, Screen s (C i).triCat (E i)} (S : Scope g P R)

lemma exists_scope {k : ℝ} (c : ∀ i, (R i).Cohom)
    (h : ∀ i l X, len _ (((R i).view l).sample X) ≤ k * (P i).mass X) :
    ∃ S : Scope g P R, S.screen.Cohom := by
  choose V c v using fun l =>
    Collect.exists_collector (g := g) (fun i => c i l) (fun i => h i l)
  let w l := (v l).some
  choose e r using fun t k =>
    Collect.carries (w (s.atTerm t k)) (w _) (fun i => (R i).edge t k)
  exact ⟨⟨⟨V,e⟩,w,fun X t k => r t k X⟩,c⟩

lemma pos_iff (X : g.Air P) : S.screen.Pos X.z ↔ ∀ l j, j ≠ 0 →
    g.bar (fun i => len _ (obs ((R i).view l) (X.1 i) j)) = 0 := by
  simp only [Screen.pos_iff_zero, ← (g.cost_faithful E).eq_zero,
    fun l => (S.compare l).cost_obs]

lemma pos (X : g.Air P) (h : ∀ᶠ i in g.f, (R i).Pos (X.1 i)) :
    S.screen.Pos X.z :=
  (S.pos_iff X).mpr fun l j hj => (g.congr (h.mono fun _ k =>
    (len_faithful _).eq_zero.mpr (Screen.pos_iff_zero.mp k l j hj))).trans g.bar_zero

end Scope

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

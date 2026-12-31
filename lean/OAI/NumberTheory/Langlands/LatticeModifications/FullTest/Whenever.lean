module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Surface
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestWidths
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp

/-!
# High saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG

variable [Serre.Available.{0}]

/-- Detection still works if cheap contexts only tested with width sufficiently high.
For fixed X one can thus require even all total tested widths strictly positive in
all face colors. -/
def Surmounts (S : Stock M) :=
  ∀ X, ¬ S.test.null X → ∀ W, S.Used W → ∀ γ : S.F → ℚ,
    ∃ y : Context M Idle, S.Cheap y ∧ y.Use S.s W ∧
      (∀ i : S.F, γ i ≤ y.sheet.tag.width i) ∧ ¬ S.Reads X y

lemma Detects.surmounts [MoritaLaw] (k : S.Detects) {d} (a : S.Arsenal d)
    (b : S.E.Basic) (g : S.test.Ranked) : S.Surmounts := by
  have h : S.Safe := ⟨b,a.toIdeal,a.spire,k.toScans⟩
  intro X n W u γ
  by_contra v
  obtain ⟨p,e,_⟩ := g.realize (-γ) _ zero_le_one
  obtain ⟨R,r,w⟩ := h.reserve X {p} (Set.finite_singleton _) u
  apply n
  refine (k.floats X).mp ⟨together R W,r.used.union u,fun x c use => ?_⟩
  by_contra no
  obtain ⟨y,b,bad,covers,t,f⟩ :=
    w x c.toOK (use.mono (In.left (s := S.s) _ _))
      (use.mono (In.right (s := S.s) _ _)) no
  apply v
  refine ⟨y,f c,t,?_,?_⟩

  · intro i
    have z : 0 ≤ y.sheet.tag.width i + p.val.tag.width i :=
      (covers p rfl).white.nonneg i
    have j : p.val.tag.width i = - γ i := congrFun e i
    rw [j, ←sub_eq_add_neg] at z
    exact sub_nonneg.mp z
  · rw [k.reads b, not_not]
    exact bad

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest


/-!
# Whenever a fresh context brings all terms into the positive range
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission

variable {I : Type} {M : Machine I}

namespace Stock
variable {S : Stock M} [Serre.Available.{0}]

/-- "Evaluation" includes evaluating with marker.
Here pre is *any* disjoint prefix from our packet supply (no extra inventory policy
required, no role restriction). Marker faster than the lot. Then:

* The domain is `spot`: the prefix is disjoint, the marker faster,
  and total width white.
* On this domain, we have honest evaluations, and every primitive relation
  reads acyclic. -/
theorem Scans.whenever (g : S.Scans) {r} {pre : Sheet M.N Idle} (a : Broad M S.s r pre)
    (b : Stamp M) (n : b.Normal S.s) (v : S.s.Before pre.box.use b.text) :
    let x : Context M Idle := ⟨b,pre⟩
    (∀ p, S.spot x p → Glint S.s b.mark (x.sheet * p.val)) ∧
      ∃ h : S.Proper x.sheet (S.spot x), h.reading.Basic := by
  let x : Context M Idle := ⟨b,pre⟩
  have t := Meter.ofMarked (n.marked (D := Idle))
  have k : Meter S.s b.mark x.sheet := t.mul a (by
    change ∀ᶠ i in S.U.f, Disjoint (b.batch.use i) _
    rw [Stamp.use]
    exact v.disjoint.mono fun _ h => h.symm) v
  obtain ⟨_,m⟩ := k.hasMass
  have d (p) (w : S.spot x p) : Glint S.s b.mark (x.sheet * p.val) := by
    refine ⟨k.mul p.ok.toBroad ?_ w.use.2,w.white⟩
    have sub : ∀ᶠ i in S.U.f, x.sheet.box.use i ⊆ b.text i ∪ pre.box.use i := by
      rw [← Stamp.use]
      exact t.clean.use_mul a.clean
    filter_upwards [sub,w.use.2.disjoint,w.use.1] with i h e f
    exact (Finset.disjoint_union_left.mpr ⟨e.symm,f⟩).mono_left h
  exact ⟨d,g.primitive d m⟩

/-- Final marker faster than *any* prefix or packet in this test. -/
def Last (S : Stock M) (b : Stamp M) : Prop :=
  b.Normal S.s ∧
    ∀ {r p}, Broad M S.s r p → S.s.Before p.box.use b.text

end Stock

/-- Always such a marker; in fact the canonical marker. -/
theorem last {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) (π) :
    (stock P π).Last P.bill.stamp := by
  obtain ⟨n,v⟩ := h.scenery.final h.decks
  exact ⟨n,fun a => v _ a.allowed a.usage.spare⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

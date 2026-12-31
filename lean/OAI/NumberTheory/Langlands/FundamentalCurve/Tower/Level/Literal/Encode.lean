module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Shade
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Splice
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GridRack
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds

/-!
# Encoding and extending rolls
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K] [L.BenchKit] [L.Running]
open scoped BenchKit
open Wires.Denoms


open Shadow
variable {a : Instrument n d X}

/-- A colored instrument can be encoded on a single word (moving to
a fresh row as in `Wires.Denoms.Rig.Dress`). -/
lemma encode (hn : 0 < n) (hx : X.Pos) (h : Color a.act) :
    ∃ w, Nonempty (Roll a w) := by
  have hw : 0 < L.wires.size X.tag := by rwa [X.size_tag]
  obtain ⟨i,hi,_⟩ := B.pool.fresh_finset ∅ ⟨X.tag,hw⟩
  let w := B.pool.single _ i hi
  have tag : X.tag = w.baseObj := rfl
  let F := L.game.stage (context L n)
  let p (x : a.C) (u) := echo X tag (a.act u x)
  have hb : ∀ s ∈ Set.range p, s ∈ F.bg {i} := by
    rintro _ ⟨x,rfl⟩
    rw [← (show w.rows = {i} by simp [w])]
    exact (L.rigGame.bg hn w).mpr (h x)
  have hc : ∀ s ∈ Set.range p, ∀ t ∈ Set.range p, Commute s t := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    refine funext fun u => ?_
    change p x u * p y u = p y u * p x u
    dsimp only [p]
    rw [← echoMap_eq,← echoMap_eq]
    exact ((Commute.all x y).map _).map _

  obtain ⟨z,-,hz⟩ := F.fresh_observables _ hb hc _ (Pool.finite_small ∅)
  have rows : (w.move z).rows = {z i} := by simp [w]
  rw [← rows] at hz
  refine ⟨w.move z, splice_entries hn rfl (fun x => ?_)⟩
  have h := hz _ ⟨x,rfl⟩
  exact ⟨⟨h.chart,h.chart_mem⟩,fun _ => L.frame_good.move w z _⟩

variable {w : B.pool.Word}

section
omit [Division] [Algebra K0 B.k] [L.Running]

omit [SecondCountableTopology T.K] [L.BenchKit] in
lemma tag_pair (tag : X.tag = w.baseObj) (v : B.pool.Word) (h) :
    (X.tensor (hard L v.baseObj)).tag = (w.pair v h).baseObj :=
  congrArg (· ⊗ₒ v.baseObj) tag

lemma echo_pair (tag : X.tag = w.baseObj) (v : B.pool.Word) (h) (x) :
    echo _ (tag_pair tag v h) (X.wr _ x) = echo X tag x := by
  have aux {U : L.wires.C} (e : U = w.baseObj) (x : Mor U U)
      (e' : U ⊗ₒ v.baseObj = (w.pair v h).baseObj) :
      B.put (w.pair v h) (e' ▸ (x ▷ₐ v.baseObj)) = B.put w (e ▸ x) := by
    subst U
    change L.frame.put (w.pair v h) (x ▷ₐ v.baseObj) = L.frame.put w x
    simpa [L.frame_good.aid] using! L.frame_good.pair w v h x (aid _)
  unfold echo
  rw [show KEnd.hom (X.wr _ x) = KEnd.hom x ▷ₐ _ from rfl,X.send_wr]
  exact aux tag _ _
end

lemma append (hn : 0 < n) (R : Roll a w) (v : B.pool.Word) (h) :
    ∃ S : Roll (a.seat (hard L v.baseObj)) (w.pair v h),
      ∀ c, (S.ink c).val = (R.ink c).val := by
  classical
  have le : sheet L n w ≤ sheet L n (w.pair v h) :=
    (L.game.stage _).word_mono (by rw [Pool.Word.rows_pair]; exact Finset.subset_union_left)
  let ink := (Subalgebra.inclusion le).comp R.ink
  obtain ⟨S,e⟩ := splice (a := a.seat (hard L v.baseObj)) hn
    (tag_pair R.tag v h) ink (fun p x => by
      change view p (R.ink x).val = echo _ _ (X.wr _ (a.act p x))
      erw [R.view_eq,R.ink_eq,echo_pair])
  exact ⟨S,fun _ => by rw [e]; rfl⟩

lemma enroll (hn : 0 < n) (R : Roll a w) (x y : Screen L n) :
    ∃ (Z : L.Spool) (v : B.pool.Word) (S : Roll (a.seat Z) v),
      Z.Pos ∧ (∀ c, (S.ink c).val = (R.ink c).val) ∧
        x ∈ sheet L n v ∧ y ∈ sheet L n v := by
  classical
  obtain ⟨I,hx⟩ := x.property
  obtain ⟨J,hy⟩ := y.property
  obtain ⟨v,hv⟩ := B.pool.exists_word ((I ∪ J) \ w.rows)
  have h : Disjoint w.rows v.rows := by rw [hv]; exact disjoint_sdiff_self_right
  obtain ⟨S,e⟩ := append hn R v h
  have hs : I ∪ J ≤ (w.pair v h).rows := by
    rw [Pool.Word.rows_pair, hv]; exact le_sup_sdiff
  refine ⟨_,_,S,?_,e,hx.mono (le_sup_left.trans hs),hy.mono (le_sup_right.trans hs)⟩
  rw [Pos,← size_tag]
  exact Wires.word_pos (W := L.wires) v

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

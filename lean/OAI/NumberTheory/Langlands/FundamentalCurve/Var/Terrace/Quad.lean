module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Rect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Shuffle
import OAI.CategoryTheory.Langlands.TensorInterchange

/-!
# Horizontal degrees on rectangles
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter _root_.Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace

open CategoryTheory.Langlands

variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

abbrev cuts (w : Ctx Noise) (E : Clear U R) := Sb (P.rack.rawRoom w E)

def box (s : P.cuts w E) (u : P.cuts v F) : P.cuts (w.pair v) (E ⊗ₒ F) :=
  (tInterchange ..).hom.push (s.tensor u)

lemma box_through (s : Sb (Dye (P.rack.room w E))) (u : Sb (Dye (P.rack.room v F))) :
    P.box ((P.rack.roomIso w E).hom.push s) ((P.rack.roomIso v F).hom.push u) =
      (P.rack.roomIso (w.pair v) (E ⊗ₒ F)).hom.push
      (((amber (last V U) R).map
        (tInterchange (w.eval P.rack.slot) (P.rack.amp E)
          (v.eval P.rack.slot) (P.rack.amp F)).hom).push (s.tensor u)) := by
  rw [box, ← Sb.push_tensor, ← Mor.seq_push, ← Mor.seq_push, amber_interchange]
  apply congrArg (fun f => Mor.push f _)
  have e := tInterchange_nat (P.rack.liftIso w).hom (aid (P.rack.rawAmp E))
    (P.rack.liftIso v).hom (aid (P.rack.rawAmp F))
  rw [tMap_aid] at e
  exact e

variable [U.CI] [T2Space G] [CompactSpace G] [OnClock D] [NozzleAPI] [ChargeTensorAPI]

/-- Given a firing on a product word, find factor firings recovering
the exact degree formula on rectangles. -/
lemma fired_box {x} {φ : P.Grade (w.pair v) (E ⊗ₒ F)} (h : P.Fired x φ) :
    ∃ (a : P.Grade w E) (b : P.Grade v F),
      P.Fired (x ∘ Sum.inl) a ∧ P.Fired (x ∘ Sum.inr) b ∧
      ∀ (s : P.cuts w E) (u : P.cuts v F) (r t : ℝ),
        a s = r → b u = t → φ (P.box s u) = ((r * rk u + t * rk s : ℝ) : EReal) := by
  obtain ⟨d,hd,ks⟩ := h
  have h₁ (i : w.pos) : (d (.inl i)).Reads (last V U) Q.π (x (.inl i)) := hd _
  have h₂ (i : v.pos) : (d (.inr i)).Reads (last V U) Q.π (x (.inr i)) := hd _
  let A := P.bench.batch w E (d ∘ Sum.inl)
  let B := P.bench.batch v F (d ∘ Sum.inr)
  let C := P.bench.batch (w.pair v) (E ⊗ₒ F) d
  have ha : Hard A := P.batch_hard (x := x ∘ Sum.inl) h₁ _
  have hb : Hard B := P.batch_hard (x := x ∘ Sum.inr) h₂ _
  have hc : Hard C := P.batch_hard hd _
  have hf : Fold (A.tensor B) C (tInterchange ..) := by
    have k := Fold.interchange (P.bench.run w (d ∘ Sum.inl)) (.idle D (P.rack.amp E))
      (P.bench.run v (d ∘ Sum.inr)) (.idle D (P.rack.amp F))
    rw [idle_tensor] at k
    exact k
  obtain ⟨a,ka⟩ := P.exists_score (x := x ∘ Sum.inl) (d := d ∘ Sum.inl) h₁ E
  obtain ⟨b,kb⟩ := P.exists_score (x := x ∘ Sum.inr) (d := d ∘ Sum.inr) h₂ F
  refine ⟨a,b,⟨_,h₁,ka⟩,⟨_,h₂,kb⟩,fun s u r t => ?_⟩
  obtain ⟨s,rfl⟩ : ∃ t, (P.rack.roomIso w E).hom.push t = s :=
    ⟨_,(P.rack.roomIso w E).hom_epic.push_pull s⟩
  obtain ⟨u,rfl⟩ : ∃ t, (P.rack.roomIso v F).hom.push t = u :=
    ⟨_,(P.rack.roomIso v F).hom_epic.push_pull u⟩
  have rs : rk ((P.rack.roomIso w E).hom.push s) = rk s :=
    (len _).sb_push_monic (P.rack.roomIso w E).hom_monic _
  have ru : rk ((P.rack.roomIso v F).hom.push u) = rk u :=
    (len _).sb_push_monic (P.rack.roomIso v F).hom_monic _
  rw [ka s, kb u, P.box_through, ks, ← A.degree_apply ha.valid.degreeOK,
    ← B.degree_apply hb.valid.degreeOK, ← C.degree_apply hc.valid.degreeOK,
    hf.degree_eq (ha.tensor hb) hc, rs,ru]
  exact ha.degree_rect hb

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

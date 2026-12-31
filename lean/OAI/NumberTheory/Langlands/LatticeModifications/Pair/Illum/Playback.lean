module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.PaidFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Fenestration
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Stack
import OAI.NumberTheory.Langlands.Reassemble

/-! # Returning to a record -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum


open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section
open _root_.CategoryTheory DG

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
variable {A : I → Ac.{0}} [∀ i, Abel (A i)] [∀ i, Measured (A i)] {B D : Ac.{0}}

local notation "R" => U.ranked A

/-- A viewer returns along `F` to a gather of the row viewers. -/
def ReturnsTo (F : AF D K.cat.triCat.ac) (E : AF B (R).cat)
    (w : AF D B) (v : ∀ i, AF (C i).triCat.ac (A i)) :=
  ∃ V, Receives K v V ∧ Nonempty (AI (w.seq E) (F.seq V))

variable {K} {F : AF D K.cat.triCat.ac} {E : AF B (U.ranked A).cat}
  {w w' : AF D B} {v v' : ∀ i, AF (C i).triCat.ac (A i)}

lemma ReturnsTo.redirect [Stable K.pre] (l : Nonempty (AI w w'))
    (r : ∀ i, Nonempty (AI (v i) (v' i))) (h : ReturnsTo K F E w v) :
    ReturnsTo K F E w' v' := by
  obtain ⟨V,h,j⟩ := h
  exact ⟨V,h.redirect r,⟨(l.some.symm.post E).trans j.some⟩⟩

lemma ReturnsTo.descend (G : AF (R).cat B)
    (i : Nonempty (AI (.id _) (E.seq G))) (h : ReturnsTo K F E w v) :
    ∃ j : K.Gather R v, Nonempty (AI w (F.seq (j.get.seq G))) := by
  obtain ⟨_,⟨j,rfl⟩,h⟩ := h
  exact ⟨j,⟨(i.some.pre w).trans (h.some.post G)⟩⟩

end

open _root_.CategoryTheory DG Probe Lab

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable [Db.Law] [PackLaw] [U.CI]
variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {L : Lab ι}
variable {A : Scene L} {m : Seal.Mode}
variable {B : Catalog U L}
variable {G : Graph} {S : I → Graph} {f : G.Map A.seed}
variable {H : Heart} {Z : I → Heart}
variable {E : AF H.C (Heart.step U Z).C}
variable {h : ∀ i, G.Dap (S i)}
variable {R : Roll G (Line ℚ d) H.C}
variable {r : ∀ i, Roll (S i) (Line ℚ d) (Z i).C}
variable {W : ∀ i, Roll G (Line ℚ d) (Z i).C}
variable {y : ∀ i, (S i).Rep (B.C i).Obj}

variable {F : (A.sec m).C ⟶ B.book.C}
variable {j : Light (A.sec m).C H.coin.metal d}
variable {k : ∀ i, Light (B.C i) (Z i).coin.metal d}



lemma playback [SealLaw] [PrismLaw] [ComparisonAPI]
    {s : Stencil σ ι} {b n : ℕ}
    (ha : A.Ready) (ab : (A.sec m).P.Bench b) (cover : s.Covers L) (stock : B.Stock n)
    (res : (A.gen m).Resolves f)
    (sc : E.Scales 1)
    (a : B.Echoes (A.sec m) ((A.gen m).pre f) (fun i => (h i).fill (y i)) F)
    (panes : Fenestration U E h R r W) (high : R.High)
    (u : H.coin.Tails) (z : ∀ i, (Z i).coin.Tails)
    (s₁ : j.Shines L s (A.sec m).P.price 1)
    (s₂ : Light.Arrayed B k s 1)
    (x₁ : j.Frame (R.post H.coin.up) ((A.gen m).pre f))
    (draw : ∀ i, (k i).Draws ((r i).post (Z i).coin.up) (y i)) (t) :
    ReturnsTo B.bup (acFunctor F.h) E (paidCell H.coin j t)
      (fun i => paidCell (Z i).coin (k i) t) := by
  let M := fun i => (Z i).coin.metal
  have : Stable B.bup.pre := stock.inPrint.valid.pre_stable
  have : Stable (Metal.bup U M).pre := (Metal.matchesNow ..).valid.pre_stable
  let Y := Heart.stepCoin U Z
  let K := Light.pack B.bup k
  have spin : Light.Spin B.bup k K := s₂.spin stock.inPrint cover
  have v : Y.Tails := Heart.stepTails ..
  obtain ⟨c⟩ := currency v u sc
  have ri : Receives (Metal.bup U M) (fun i => (Z i).coin.H0) Y.H0 :=
    PlayData.reassemble U Z z
  refine ⟨paidCell Y K t,ri.spin spin t,?_⟩
  have p := panes.splice (stack_valid U Z) (Filter.Eventually.of_forall draw)
  obtain ⟨x₂⟩ := p.draws spin a.issues
  have hi : (R.post (us E)).High := fun i => high i
  obtain ⟨g⟩ := ha.sparseSquare v.metal res (F := F) (Iso.refl _)
    (hi.positive Y) (c.forward x₁) x₂ cover (s₁.post u.metal c.shows)
    ((s₂.shines stock.inPrint).comp (fun _ hw =>
      a.shows ab stock.inPrint.bench hw (.self hw)))
  have d : AI (cell (Light.post j c.post) t) ((acFunctor F.h).seq (cell K t)) :=
    aiso (F := strip (Light.post j c.post) t) (G := F.h ⋙ strip K t)
      (g.line t).symm
  exact ⟨(c.past j t).trans (d.post _)⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze

/-!
# Stage: a strong squeeze certificate for passing between lamps

As in `Squeeze`, but requiring also joint injectivity at the
target width. In return this suffices to transport along shades.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {p : Lamps M} (s : Station I)

def StrongJointRaise (x y : Qty) (P Q R S : Plate p) {n : ℕ}
    (Y : Fin n → I → Tokens) : Prop :=
  ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
    (∀ j, OrdPay s x P R (f j)) ∧ JointPull s y Q S f ∧
    JointPull s y (p := p) ⊥ ⊥ f

def StrongPeels (x y : Qty) (P Q R S R' S' : Plate p) (w : Qty) (k n : ℕ) : Prop :=
  ∀ Y : Fin k → Fin (n+1) → I → Tokens, (∀ j, Block s w (Y j)) →
    (∀ᶠ i in s.U.f, Pairwise (fun j l => Disjoint (full (Y j) i) (full (Y l) i))) →
    StrongJointRaise s x y P Q R S (fun j => full (Y j)) ∧
    ∀ j, ∃ (E : Battery M) (f : ∀ t, StepOp (Y j t) E), RankOne M s.U E ∧
      Generate s x R' R f ∧ ∀ t, OrdPay s (y + n • w) S' S (f t)

inductive Stage : Qty → Qty → Plate p → Plate p → Prop
 | top {x y P} : Stage x y P ⊤
 | bot {x y Q} : Stage x y ⊥ Q
 | mono {x y P Q R S} :
     OrdLE s x R P → Stage x y P Q → OrdLE s y Q S → Stage x y R S
 | limit {x y P Q} (R S : ℝ → Plate p) :
     (∀ δ > 0, OrdLEUpTo s x P (R δ) δ) →
     (∀ δ > 0, OrdLEUpTo s y (S δ) Q δ) →
     (∀ δ > 0, Stage x y (R δ) (S δ)) →
     Stage x y P Q
 | raisePack {x y P Q R S w} (k : ℕ) :
     StepWidth s w →
     (∀ Y, Block s w (n := k) Y → StrongJointRaise s x y P Q R S Y) →
     Stage (x + w) (y + w) R S →
     Stage x y P Q
 | peelPack {x y P Q R S R' S' w} (k n : ℕ) :
     StepWidth s w →
     StrongPeels s x y P Q R S R' S' w k n →
     Stage (x + n • w) (y + n • w) R' S' →
     Stage x y P Q

variable {s} {x y w : Qty} {P Q R S R' S' : Plate p}

lemma StrongJointRaise.weak {n : ℕ} {Y : Fin n → I → Tokens}
    (h : StrongJointRaise s x y P Q R S Y) :
    JointRaise s x y P Q R S Y := by
  obtain ⟨E,f,he,hp,hj,-⟩ := h
  exact ⟨E,f,he,hp,hj⟩

lemma StrongPeels.weak {k n : ℕ} (h : StrongPeels s x y P Q R S R' S' w k n) :
    Peels s x y P Q R S R' S' w k n := by
  intro Y hY hdisj
  obtain ⟨hj,hg⟩ := h Y hY hdisj
  exact ⟨hj.weak,hg⟩

lemma Stage.squeeze (h : Stage s x y P Q) : Squeeze s x y P Q := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | mono hr _ hs ih => exact .mono hr ih hs
  | limit R S hr hs _ ih => exact .limit R S hr hs ih
  | raisePack k hw h _ ih =>
    exact .raisePack k hw (fun Y hY => (h Y hY).weak) ih
  | peelPack k n hw h _ ih =>
    exact .peelPack k n hw h.weak ih

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Lyrics
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Rank checks before realization -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]

namespace Receiver

variable (r : Receiver F D)

variable {U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K J : Type} [Fintype K] [Fintype J]


/-- Input wire in color-changed heart. -/
abbrev slot (A) := P.op (F.A r.σ A) F.B

/-- Span, as seen in raw color-changed heart. -/
def rear (a : Note E U) (ok : band R (E.S.obj U)) :
    Mor (r.slot a.A) (r.b.on r.σ ⟨_,ok⟩) :=
  .heart ((F.iso r.σ a.A).hom ≫ (h.act r.σ).map a.span)

/-- Sensor arrow to imitate a note. -/
def key (M : Layout F.B) {A : Blend R} {C : P.Left} (l : M.Λ → Mor (F.A r.σ A) C) :
    Mor (r.slot A) (P.op C M.D) :=
  ∑ j, P.op.map (l j) (M.r ≫ₐ M.e j)

variable {M : Layout F.B} {cold : Cooled R.G (R.X 1) U}
variable (ok : band R (E.S.obj U))

/-- Given a camera calibration, we can predict ranks for notes.
Entries keep support≤one right-local sensor per note.
 -/
lemma calibrated {tests} {δ p : ℝ}
    (locality : F.Local) (see : Sees F M cold r.σ tests δ p)
    (a : K → Note E U) (use : ∀ i, tests (a i).m) :
    ∃ (C : P.Left) (l : (i : K) → M.Λ → Mor (F.A r.σ (a i).A) C),
      P.rank C ≤ p ∧
      ∀ Z (g : (i : K) → Mor Z (r.slot (a i).A)),
        |(lengthR R).rk (∑ i, g i ≫ₐ r.rear (a i) ok) -
         (lengthR R).rk (∑ i, g i ≫ₐ r.key M (l i))| ≤ δ := by
  let A : Blend R := ⟨_,cold⟩
  choose b eq using fun i => locality r.σ (a i).A A (a i).l
  let t i := P.op.map (b i) (aid F.B)
  have w i : (r.rear (a i) ok).unheart = (t i).unheart ≫ (F.iso r.σ A).hom ≫
      (h.act r.σ).map (E.β.app U ≫ (a i).m.app U) := by
    dsimp only [rear, Mor.unheart_heart, Note.span]
    erw [Functor.map_comp, ←Category.assoc, eq i, Category.assoc]
    rfl
  obtain ⟨C,l,price,cal⟩ := see K _ use
  have k i : r.key M (fun j => b i ≫ₐ l i j) = t i ≫ₐ r.key M (l i) := by
    rw [key,key,Mor.seq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←P.op.map_seq,Mor.aid_seq]
  refine ⟨C,fun i j => b i ≫ₐ l i j,price,?_⟩
  intro Z g
  simp only [k,lengthR,Price.sine_rk]
  refine (?_ : _ = _).trans_le (cal Z.1 (fun i => (g i ≫ₐ t i).unheart))
  have sum {X Y : R.D} (v : K → Mor X Y) :
      (∑ i, v i).unheart = ∑ i, (v i).unheart := rfl
  rw [sum,sum]
  simp only [Mor.unheart_seq,w,Category.assoc]
  rfl

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay

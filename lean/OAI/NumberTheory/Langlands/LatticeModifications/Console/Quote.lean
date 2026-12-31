module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Trials
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Rebate
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Spectator
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Pricing eligible packets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac
open Supply

variable {B : Bench} {W : Heart} {R : Graded B.N Grade} {e : B.Eye W}

namespace Live

theorem len_eq (h : Live e) (X : B.N) :
    len W.C (e.eval X) = B.rank X := by rw [e.len_eval, h.scale, one_mul]

theorem tallies (h : Live e) : (cost e).Tallies where
  rank_tensor := B.rank_tensor
  rank_bipro A := by
    change B.rank _ = ∑ _, B.rank _
    simp only [← h.len_eq, (len _).iso (e.eval.biproIso A), (len _).apply_bipro]

private theorem paid (h : Live e) {X Y : B.N} (f : Mor X Y) :
    (cost e).cost f = (len W.C).rk (e.eval.map f) := by
  unfold cost Bench.Eye.cost
  rw [h.scale]
  exact div_one _

theorem deficit (h : Live e) {X Y : B.N} (f : Mor X Y) :
    (cost e).deficit f = shortfall (e.eval.map f) := by
  rw [Cost.deficit, shortfall, h.len_eq, h.paid]
  rfl

theorem error (h : Live e) {X Y : B.N} (f : Mor X Y) :
    (cost e).error f = bill (e.eval.map f) := by
  rw [Cost.error, Cost.loss, bill, h.deficit, h.len_eq, h.paid]
  rfl

end Live

namespace Trial

variable {n : ℕ} (T : Trial n)

abbrev tailGrade (j : Fin n) : Grade := deg (T.C \ T.bank.word j)

variable {F : Face} {K : Kit} {s : Scale} {m : Marker} {z : Grade}
variable {a δ : ℝ} {T}

private theorem deg_split (g : T.Good F K m z a δ) (j : Fin n) :
    deg (T.bank.word j) + T.tailGrade j = deg T.C := by
  have sub := (T.bank.subset j).trans g.fits.2.1
  rw [tailGrade, ← deg_union (by exact Finset.disjoint_sdiff), Finset.union_sdiff_of_subset sub]

theorem Good.step_grade (g : T.Good F K m z a δ) (j : Fin n) :
    T.v j + T.tailGrade j = z := by
  rw [← g.behind j, add_assoc, deg_split g, g.target]

/-- Rates suffice to price an input of geometric bound `M` to error
`u` per unit of load, with trimming tolerance `η`. -/
def Rates (T : Trial n) (F : Face) (K : Kit) (m : Marker) (z : Grade)
    (s : Scale) (R : Graded B.N Grade) (e : B.Eye W) (M u η : ℝ) : Prop :=
  F.Nonempty ∧ ∃ a δ L d r, T.Good F K m z a δ ∧
    Rebate K F s R.book (cost e) L u d δ η r ∧ M ≤ L ∧ a ≤ L ∧ a ≤ d ∧ r ≤ n

variable {M u η : ℝ} {S : Screen R e} {w : e.Power}

theorem Rates.grade (h : T.Rates F K m z s R e M u η) (j : Fin n) :
    T.v j + T.tailGrade j = z := by
  obtain ⟨_,_,_,_,_,_,g,_⟩ := h
  exact g.step_grade j

variable (t : ∀ j, S.toDisplay.Step w (T.v j) (T.tailGrade j) z)
variable (p : Faucet e (R.v ∘ T.tailGrade) (T.bank.copies s m) (η * s.unit m))

theorem quote (rate : T.Rates F K m z s R e M u η) (h : Live e) (hz : S.allowed z)
    (x : Atom B.N Grade) (hx : T.Eligible F K M x.g) :
    bill ((row t p).app (S.j (bead R e x))) ≤ B.rank x.aux * (u * s.unit m) := by
  obtain ⟨f,_,_,_,_,_,g,r,ma,al,ad,b⟩ := rate
  obtain ⟨A,hA,dis,bef,degA⟩ := hx
  let Z j := A ∪ T.bank.word j
  have ha j : x.g + T.v j = deg (Z j) := by
    rw [← g.behind, ← add_assoc, degA,
      deg_union (dis.mono_right ((T.bank.subset _).trans g.fits.2.1))]
  have hb : x.g + z = deg (A ∪ T.C) := by rw [← g.target, ← add_assoc, degA, deg_union dis]
  have hh j : deg (Z j) + T.tailGrade j = deg (A ∪ T.C) := by
    rw [← ha, add_assoc, g.step_grade, hb]
  have mul j :
      R.book.mul (Z j) (T.C \ T.bank.word j) (A ∪ T.C) = R.mul (hh j) := dite_eq_left (hh j)
  have reb := r.bank (hA.mono ma) (g.test.mono al) (fun j => (g.test.bound j).trans ad)
    g.plain dis f T.bank g.fits bef b _ (Or.inr ⟨rfl,g.margin⟩)
    p.trim p.rank
    (fun j => .inr ⟨_,rfl,(h.deficit _).le.trans (p.fee j)⟩)
    p.rotor p.hot
  rw [h.error] at reb
  refine le_trans (bill_bead (fun i : Copies (T.bank.copies s m) => t i.1) hz p.leg x
    (fun i => deg (Z i.1)) _ (fun i => ha i.1) hb (fun i => hh i.1)).le ?_
  refine mul_le_mul_of_nonneg_left ?_ (B.rank_nonneg _)
  simp only [Z] at mul
  simp only [mul] at reb
  exact reb

theorem quote_pkt (rate : T.Rates F K m z s R e M u η) (h : Live e) (hz : S.allowed z)
    (x : Pkt B.N Grade) (hx : ∀ i, T.Eligible F K M (x.term i).g) :
    bill ((row t p).app (S.j x)) ≤ load x * (u * s.unit m) := by
  refine le_trans (bill_sum (row t p) (S.j.mapBipro (split R e.active x))).le ?_
  calc
    _ ≤ ∑ i, B.rank (x.term i).aux * (u * s.unit m) :=
      Finset.sum_le_sum fun i _ => quote t p rate h hz _ (hx i)
    _ = _ := (Finset.sum_mul ..).symm

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.Console

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Riff
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Audible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps

/-! # The receipt from an audible short slot -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Renewal Width

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} [R.Full] {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
variable {d : Type} [Fintype d]
variable {v : (d → ℂ) →ₗ[ℂ] m.height s close} {w : ℝ} {D : Set (Width d)}
variable {T T' : Diagram d R.B}

structure Test (l : t.Label G) (f : Profile G) (w : ℝ) : Prop where
  ok : l.SlotOK 0 f
  reg : l.RegularLSC f
  pos : 0 < f.mass
  narrow : f.mass < w

structure Receipt (l : t.Label G) (f : Profile G) (b : ℝ) {A B : R.B}
    (a : Mor A B) : Prop where
  neutral : (A : R.Bundle).Neutral
  tape_rank : brank A = b
  slot_rank : brank B = f.mass
  cost : bdeg B = l.slotCost f + f.moment * (brank A - brank B)
  low : f.mass < b → (R.obj.map a).Epic ∧ KernelBelow (R.obj.map a) (-f.moment)

variable [SetupPricesAPI] [RatesAPI] [EvalSlopeAPI]
variable {f : Profile G}

omit [Division] [R.Full] in
theorem receipt (h : l.RunSetup m) (k : Test l f w)
    (X : Pennant P L G) (hx : X.label.UnitPhase m) (pos : 0 < w + X.shift)
    {A B : R.B} (i : IsoA A (X.T w).inB) (j : IsoA B (X.slot w f).inB)
    {a : Mor A B}
    (ha : a ≫ₐ j.hom = i.hom ≫ₐ (show Mor (X.T w).inB _ from X.eval w f)) :
    Receipt l f (w + X.shift) a := by
  have run : X.label.RunSetup m := ⟨hx,h.arith,h.trimmed,h.form⟩
  have r := RatesAPI.compare h.prices run.prices rfl (fun _ _ => rfl)
  have ok : X.label.SlotOK (w + X.shift) f := r.slotOK ▸ k.ok.all_width _
  have ar : brank A = w + X.shift :=
    (brank_iso i).trans ((hx.tape.rank pos.le).trans (by rw [hx.mult,one_mul]))
  have br : brank B = f.mass :=
    (brank_iso j).trans ((run.prices.slots.valid.rank ok).trans
      (by rw [Tape.Label.slots_mult,hx.mult,one_mul]))
  refine ⟨(hx.tape.neutral pos.le).of_iso (R.obj.iso i),ar,br,?_,?_⟩
  · rw [ar, br, r.cost k.ok.eligible, mul_comm]
    exact (bdeg_iso j).trans (run.prices.deg ok)
  intro fee
  have low := EvalSlopeAPI.law run.fair ok k.reg.2 pos.le
  have e := run.prices.slots.valid.eval_epic ok fee
  let I := R.obj.iso i
  let J := R.obj.iso j
  have eq : R.obj.map a ≫ₐ J.hom = I.hom ≫ₐ X.eval w f := ha
  refine ⟨?_,low.mono I.hom_monic eq⟩
  have id : R.obj.map a = I.hom ≫ₐ X.eval w f ≫ₐ J.inv := by
    rw [← Mor.seq_assoc, ← eq]
    simp
  rw [id]
  exact I.hom_epic.seq (e.seq J.inv_epic)

variable [PencilExtension.{0}]

structure Vibrates (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (v : (d → ℂ) →ₗ[ℂ] m.height s close) (w : ℝ) (D : Set (Width d))
    (T' : Diagram d R.B) (f : Profile G) (S : Diagram d R.B) : Prop extends
    Riff s (completed D) T' S f.moment (l.slotCost f) where
  test : Test l f w
  rank : ∀ W ∈ D, brank (T' W) = w + score v W
  mass : brank (S 0) = f.mass
  vec : ∀ x, (f.mass : ℂ) • s.vec S x =
    (show m.height s close from f.mean (m.heightRep s close) (v x)).val

theorem Audible.vibration (b : Audible l m s v w D T)
    (h : l.RunSetup m) (hs : s.Valid)
    (ext : Boosts s D T T') (k : Test l f w) :
    ∃ S, Vibrates l m s v w D T' f S := by
  obtain ⟨S,a,hS,vec,nat,hx⟩ := b.hears k.reg k.ok k.pos k.narrow
  obtain ⟨p,q,hp,_,id⟩ := ext.2.symm
  obtain ⟨e,he,agree⟩ := PencilExtension.full hs.effective b.pencil.domain ext.1
    (hS.pencil.mono b.open_.domain (Set.subset_univ _)) (hp.seq nat)
  have r {W} (hw : W ∈ D) : Receipt l f (w + score v W) (e W) := by
    obtain ⟨X,i,j,⟨n,pn,phase⟩,score',sq⟩ := hx _ hw
    rw [← score']
    let z : IsoA (T' W) (T W) := ⟨p W,q W,(id _ hw).1,(id _ hw).2⟩
    have h' : l.RunSetup n := ⟨pn,h.arith,h.trimmed,h.form⟩
    apply receipt h' k X phase (by rw [score']; exact b.pos hw) (z.trans i) j
    rw [agree W hw, Mor.seq_assoc, sq]
    exact (Mor.seq_assoc ..).symm
  have lin : Line s (completed D) T' := by
    have fam : s.Family (completed D) T' := ⟨hs,b.open_,ext.1⟩
    refine ⟨fam,subset_completed b.zero,?_⟩
    rintro W (hw | ⟨U,u,pos⟩)
    · exact (r hw).neutral
    obtain ⟨x,xp,hi⟩ := larger_diagonal W
    exact fam.neutral_between (subset_completed u) (r u).neutral
      (r (diag_mem b.pencil.domain b.zero xp)).neutral pos.nonneg hi
  have ax (y) (hy : ∀ i, 0 ≤ y i) : diag y ∈ D := by
    simpa using b.pencil.domain.add_diag b.zero y hy
  have riff : Riff s (completed D) T' S f.moment (l.slotCost f) := by
    refine ⟨lin, ?_, hS, ⟨e,he,?_⟩, fun y hy => (r (ax y hy)).cost⟩
    · rw [(r b.zero).tape_rank]; exact b.pos b.zero
    · exact fun y hy => (r (ax y hy)).low (lt_add_of_lt_of_nonneg k.narrow
        ((isScore_score v).nonneg ((nonneg_diag_iff _).mpr hy)))
  exact ⟨S,riff,k,fun _ u => (r u).tape_rank,(r b.zero).slot_rank,vec⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

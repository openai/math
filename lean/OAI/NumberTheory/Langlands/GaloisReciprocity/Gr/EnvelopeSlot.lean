module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.EnvelopePort
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Slot
public import OAI.NumberTheory.Langlands.GradeAccess.Tuned

/-!
# Velocity slots under an ambient envelope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter

private theorem PortAt.slot {N L S : Type}
    [CompleteLattice N] [Ranked N] [CompleteLattice L] [Ranked L]
    [CompleteLattice S] [Ranked S]
    {Y : Score N} {c m : ℝ} {X : L} {y : ℝ → L}
    {F : Score S} {r : S → L} (h : PortAt Y c m X y F r)
    {b : Bins} (hb : b.Fits F)
    {f : Fin (b.n+1) → L} (hf : ∀ j, f j = y (b.edge j)) :
    SlotAt c m X f (fun j => rk (Y.ge (b.edge j))) (b.stair F) r :=
  ⟨h.prob, h.rank, h.sup, h.top,
    fun j => by rw [hb.stair_eq, hf]; exact h.le _,
    fun j => by rw [hb.stair_eq, h.hist]⟩

/-- Velocity-tuned slot. -/
structure SlotTuned {I : Type} {L S : I → Type}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    (g : GradeAccess L M) (U : UFrame I)
    (F : ∀ i, Score2 (S i)) (b : I → Bins)
    (x : g.Raw) (y : M) (r : ∀ i, S i → L i) : Prop
    extends (g.slot x y r).Tuned U F b,
      g.SlotOK U (fun i => (b i).stair (F i).toScore) x y r

namespace Transmission

variable {I : Type} {A : I → Base} [∀ i, (A i).R.Coherent]
variable {V : ∀ i, View (A i)} {N : I → Type}
  [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)]

variable {S : I → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
variable [∀ i, CutOK (N i)] [∀ i, CutOK (S i)]
  {E : Envelope V} {U : UFrame I} {Y : ∀ i, Score (N i)}
  {b : I → Bins} {B : Base} {Z : Target V B}
  (ht : Transmission U (E.source Y b) Z)
  (he : E.Selected U Y b)
  {w : ℝ} {D : Box 0.54} (hw : D.mass < w)
  {F : ∀ i, Score2 (S i)}

include ht he hw

theorem dryTuned [B.R.Coherent] {r : ∀ i, S i → (V i).Cut w}
    (hr : E.DryPort U Y w D F r) :
    SlotTuned (Z.dryAccess w) U F b (Z.box w D) (Z.finalBox w D) r := by
  have hb : ∀ᶠ i in U.f, (b i).Fits (F i).toScore := by
    filter_upwards [hr, he.prob, he.covers] with i hi hm hy using hi.fits hm hy
  have hs : (Z.dryAccess w).SlotOK U (fun i => (b i).stair (F i).toScore)
      (Z.box w D) (Z.finalBox w D) r := by
    apply ht.drySlot hw
    filter_upwards [hr, hb, he.fit (D.mass_pos.trans hw).le] with i hi hb hf
    exact hi.slot hb hf.stair_eq
  refine ⟨⟨hs.toValid, ?_, he.mesh, hb⟩, hs.slot_val⟩
  exact Filter.Eventually.mono hr (fun i hi => hi.prob)

theorem wetTuned [∀ i, (A i).R.Complete] [B.R.Complete]
    {p : Nat.Primes} {s t : ℝ} {r : ∀ i, S i → (V i).Win w p s t}
    (hst : s < t) (hr : E.WetPort U Y w p s t D F r) :
    SlotTuned (Z.wetAccess w p s t) U F b
      (Z.aperture w p s t D) (Z.aperture w p s t D) r := by
  have hb : ∀ᶠ i in U.f, (b i).Fits (F i).toScore := by
    filter_upwards [hr, he.prob, he.covers] with i hi hm hy using hi.fits hm hy
  have hs : (Z.wetAccess w p s t).SlotOK U (fun i => (b i).stair (F i).toScore)
      (Z.aperture w p s t D) (Z.aperture w p s t D) r := by
    apply ht.wetSlot hw hst
    filter_upwards [hr, hb, he.fit (D.mass_pos.trans hw).le] with i hi hb hf
    exact hi.slot hb (fun j => congrArg _ (hf.stair_eq j))
  refine ⟨⟨hs.toValid, ?_, he.mesh, hb⟩, hs.slot_val⟩
  exact Filter.Eventually.mono hr (fun i hi => hi.prob)

end Transmission

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

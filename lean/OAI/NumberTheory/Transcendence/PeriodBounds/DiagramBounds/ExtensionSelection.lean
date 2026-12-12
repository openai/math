module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketMass
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.FieldExtension
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecovery

/-! Use of tickets on an enlarged number field for K-selection.
Intended outside TR.
-/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice FourierGates VolumeComparison PriceSelection Filter ExactCosts

variable [FieldComparison.CentroidCosts] {I : Type} {L : Leaf I} {U : Ultrafilter ℕ}

abbrev PacketField.pd (d : PacketField L) (P : Prices d.K) (U : Ultrafilter ℕ)
    (free : U.toFilter ≤ atTop) : PD d.K I :=
  PD.mint P U free d.packet L.δ L.pos d.mass

abbrev PacketChoices.pd (c : PacketChoices L U) := c.d.pd c.prices U c.book.free

abbrev PacketChoices.draw (c : PacketChoices L U) (i : I) : Draw c.pd :=
  ⟨i, c.σ i, c.d.mem _, c.book.oil (c.σ i)⟩

def PacketChoices.Passes (c : PacketChoices L U) (t : Ticket c.pd Spin) :=
  ∀ i, t.Cleared (hue Bool) (c.draw i) (1/2)

lemma PacketChoices.Passes.mono {c : PacketChoices L U} {t t' : Ticket c.pd Spin}
    (h : c.Passes t) (le : t ≤ t') : c.Passes t' :=
  fun i => (h i).mono le

/-- Requirement on the k-th choice of data purchasable by imposing
a ticket list (one ticket per replica level) over any sufficiently
large district. -/
def Permit (r : ℝ) (R : PacketChoices L U → Prop) : Prop :=
  ∃ s, ∀ d : PacketField L, d.Covers s → ∀ (P : Prices d.K) free,
    ∃ t : ℕ → Ticket (d.pd P U free) Spin,
      (∀ n, (t n).Printed (hue Bool) r) ∧
      ∀ book pick,
        let c : PacketChoices L U := ⟨d,P,book,pick⟩
        (∃ᶠ n in atTop, c.Passes (t n)) → R c

namespace Permit
variable {r : ℝ} {R : PacketChoices L U → Prop}

lemma weaken (h : Permit r R) {r'} (le : r ≤ r') : Permit r' R := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, fun d hd P free => ?_⟩
  obtain ⟨t, p, ok⟩ := h d hd P free
  exact ⟨t, fun n => (p n).weaken le, ok⟩

lemma top (hr : 0 ≤ r) : Permit r (fun _ : PacketChoices L U => True) :=
  ⟨∅, fun _ _ _ _ =>
    ⟨fun _ => ⊤, fun _ => Ticket.Printed.top.weaken hr, fun _ _ _ => trivial⟩⟩

lemma all {X : Type} [Fintype X] {R : X → PacketChoices L U → Prop}
    (h : ∀ x, Permit r (R x)) :
    Permit (Fintype.card X * r) (fun c => ∀ x, R x c) := by
  classical
  choose s h using h
  refine ⟨Finset.univ.biUnion s, fun d hd P free => ?_⟩
  have cov (x) : d.Covers (s x) := hd.mono (by
    intro y hy; exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ x, hy⟩)
  choose t p ok using fun x => h x d (cov x) P free
  refine ⟨fun n => ⨅ x, t x n, fun n => ?_, fun book pick hpass x =>
    ok x book pick (hpass.mono (fun n hn => hn.mono (iInf_le _ x)))⟩
  simpa using Ticket.Printed.iInf (fun x => p x n)

lemma redeem [JointSelection] [RationalTests.Stock] [Finite I]
    (h : Permit r R) (free : U.toFilter ≤ atTop)
    (le : r ≤ printLimit I (1/2)) : ∃ c, R c := by
  obtain ⟨s, h⟩ := h.weaken le
  obtain ⟨d, hd⟩ := PacketField.exists_covers L s
  obtain ⟨P⟩ := RationalTests.Stock.available d.K
  obtain ⟨t, p, ok⟩ := h d hd P free
  have fit : (d.pd P U free).Fits P := PD.mint_fits P U free _ _ _ _
  obtain ⟨k, good⟩ := JointSelection.pick fit (show 0 < (1/2:ℝ) by norm_num) (μ := hue Bool)
    (R := fun n s => s = t n) (Eventually.of_forall (fun n => ⟨_,rfl,p n⟩)).frequently
  obtain ⟨pick, hp⟩ := d.select k.seat k.mem
  let c : PacketChoices L U := ⟨d,P,k.book,pick⟩
  refine ⟨c, ok k.book pick (good.mono ?_)⟩
  rintro n ⟨_,rfl,hn⟩ i
  have equal : (c.draw i : Draw (d.pd P U free)) = k.draw i := by
    change Draw.mk i (d.sel (pick i)) _ (k.book.oil (d.sel (pick i))) =
      Draw.mk i (k.seat i) _ (k.book.oil (k.seat i))
    congr 2
    all_goals exact hp i
  exact equal.symm ▸ hn.cleared i

lemma councils [JointSelection] [RationalTests.Stock] [Finite I]
    (free : U.toFilter ≤ atTop) :
    Nonempty (PacketChoices L U) := by
  obtain ⟨c, -⟩ := redeem (L := L) (top (le_refl 0)) free (printLimit_pos _ (by norm_num)).le
  exact ⟨c⟩

end Permit
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

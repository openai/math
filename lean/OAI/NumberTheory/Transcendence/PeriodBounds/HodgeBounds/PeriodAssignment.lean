module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Deposit
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters

/-!
# Period Family and deposits on a HyperbolicMarking

Landing a `FieldBudget` using the VHS along a hyperbolic fiber (*Arithmetic estimates* §H).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open SurfaceMetric Matrix Arena LimitStates Filter _root_.Topology
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {u : T}
  {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}

namespace ArchChart

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {E : ArchChart b} {N : ℕ}

theorem Plays.pos (h : E.Plays N) (x : P.Y) : (E.B x).Positive (E.F x) :=
  (h.antipodal x).1

variable (s : HyperbolicMarking P u)

theorem Plays.basePair (h : E.Plays N) (z : ℍ) :
    E.B (s.loft.mark z) = E.B s.atMark :=
  (h.pair_local.comp_continuous s.loft.continuous).apply_eq_of_preconnectedSpace z s.start

def stands (E : ArchChart b) (s : HyperbolicMarking P u) : ℂ → Filtration I :=
  E.F ∘ s.loft.mark ∘ UpperHalfPlane.ofComplex

lemma stands_apply (E : ArchChart b) (s : HyperbolicMarking P u) (z : ℍ) :
    E.stands s z = E.F (s.loft.mark z) := by
  simp only [stands, Function.comp_apply, UpperHalfPlane.ofComplex_apply]

open scoped ContDiff Manifold in
theorem Plays.family (h : E.Plays N) :
    Vec.PeriodFamily (fun γ => (s.mon b γ).val) (E.B s.atMark) (E.stands s) where
  rep := IsIntegralRep.of_hom ((Units.coeHom _).comp (s.mon b))
  positive z _ := by
    rw [← h.basePair s (UpperHalfPlane.ofComplex z)]
    exact h.pos _
  horizontal z hz := by
    have hc : HolAt UpperHalfPlane.ofComplex z := UpperHalfPlane.contMDiffAt_ofComplex hz
    apply h.horizontal (s.loft.mark ∘ UpperHalfPlane.ofComplex) z
        (s.loft.continuous.continuousAt.comp hc.continuousAt)
        (.of_forall fun _ => (s.loft.base _).trans (s.loft.base _).symm)
    rw [← Function.comp_assoc, show P.z ∘ s.loft.mark = Subtype.val ∘ s.p from funext s.loft.coord]
    have hp : Hol s.p := s.fleet.hol
    have hm := ((contMDiff_subtype_val.comp hp) _).comp z hc
    exact (contMDiffAt_iff_contDiffAt.mp hm).analyticAt
  isom γ := by
    have hp := h.pair_change _ _ (s.co_deck γ s.start)
    rw [h.basePair s] at hp
    exact hp
  equivariant γ z := by
    rw [stands_apply, stands_apply, s.mon_eq b γ z]
    exact h.change _ _ (s.co_deck γ z)

theorem Plays.in_grid (h : E.Plays N) (x : P.Y) (i : ℤ) (ho : Vec.Occurs (E.F x) i) :
    Grid.In N (i,0-i) := by
  have f := h.fits x
  have ilo : -(N:ℤ) ≤ i := by
    by_contra! hi
    exact ho (le_antisymm (le_top.trans ((ge_of_eq f.lo).trans (f.anti (by omega))))
      (f.anti (by omega)))
  have ihi : i ≤ N := by
    by_contra! hi
    exact ho (le_antisymm ((f.anti (by omega)).trans ((le_of_eq f.hi).trans bot_le))
      (f.anti (by omega)))
  exact ⟨⟨ilo,ihi⟩, ⟨by omega, by omega⟩⟩

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {W : Square B t} {j : α}

theorem Plays.bill (h : E.Plays N) {g : ConformalMetric (P.U u)} (hg : Fits .hyp s.p g)
    {lip e : ℝ} {d : ℕ} (fb : Vec.FieldBudget N W d j lip e) (hd : Fintype.card I ≤ d) :
    Vec.Bill g (fun γ => (s.mon b γ).val) (fun z => E.cp W j (s.loft.mark z)) lip e := by
  have hb := (fb I hd _ _ _ s.fleet hg _ _ _ (h.family s) 0
    (fun z i => by rw [stands_apply]; exact h.in_grid _ i)).1
  have ey : (fun z => E.cp W j (s.loft.mark z)) =
      Vec.field (E.B s.atMark) (Vec.line W j 0) (E.stands s) := by
    ext z
    rw [cp, h.basePair, Vec.field, stands_apply]
  rwa [ey]

/-- Pointwise nodes good on the weight-zero line. -/
def SectorCharges (N : ℕ) (W : Square B t) (j : α) : Prop :=
  ∀ i, Grid.In N (i,0-i) → (Vec.line W j 0 i).Maxwell

theorem coins {Q : PairGauge} {K : OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.LogScale B.U} {l : Filter α}
    (b : Vec.LineBudget Q K N W l) :
    ∀ᶠ j in l, SectorCharges N W j := by
  have h : {i | Grid.In N (i,0-i)}.Finite :=
    (Set.finite_Icc _ _).subset (fun _ hi => hi.1)
  exact (eventually_all_finite h).mpr fun i hi => b.node _ hi

theorem Plays.coin (h : E.Plays N) (c : SectorCharges N W j) (x) (i : ℤ) (ho : Vec.Occurs (E.F x) i) :
    (Vec.line W j 0 i).Maxwell :=
  c _ (h.in_grid x i ho)

variable [(B.arena j).FlagInterpolation] [(B.arena j).Fold] [(B.arena j).Spry] [Vec.Variations]

theorem Plays.cp_frame (h : E.Plays N) (c : SectorCharges N W j) (x)
    {q g} (hf : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame (E.B x) (E.F x) q g) :
    E.cp W j x = (StateSpace.cfamily (Vec.line W j 0 ∘ q)).wire g :=
  Vec.Variations.assignment.choice (h.pos x) (h.coin c x) hf

theorem Plays.cp_change (h : E.Plays N) (c : SectorCharges N W j) (x y p) :
    E.cp W j y = (E.cp W j x).wire (b.turn x y p) := by
  rw [cp, cp, h.change x y p]
  apply Vec.Variations.assignment.reframe (h.pos x) (h.coin c x)
    _ (b.turn_unit ..) (h.pair_change ..)
  rw [← h.change]
  exact h.pos _

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [StateSpace.ContragredientLaw] [StateSpace.IntegerLaw]

theorem Plays.deposit_change (h : E.Plays N) (c : SectorCharges N W j) (x y p) (K : Region) :
    E.deposit W j K y =
      run (DigitWindows.ccontra (Word K) (b.change x y p)) (E.deposit W j K x) := by
  rw [deposit, h.cp_change c x y p]
  exact StateSpace.restrict_wire_int ..

theorem Plays.deposit_deck (h : E.Plays N) (c : SectorCharges N W j) (K : Region)
    (γ : deck s.p) (z : ℍ) :
    E.deposit W j K (s.loft.mark (γ.val z)) =
      run (DigitWindows.ccontra (Word K) (s.mon b γ)) (E.deposit W j K (s.loft.mark z)) := by
  rw [s.mon_eq b γ z]
  exact h.deposit_change c ..

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

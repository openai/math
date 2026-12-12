module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.FormulaTests
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Semantics
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ProductBudget

/-!
# Arithmetic pivoting including projected sums

Proof of the ExpressionTests specification, for *Arithmetic estimates* §§H9,13.

* Unconditional construction of both tests with pivot
  certificates and format/coefficient budget.
* Transfer of deck rules.
* The finite reduction identities even for a locally chosen
  evaluation.
* Through-cloud meaning (under OperatorBounds) and volume formula.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice PeriodBounds TensorArrays Tensor Matrix Filter

variable {ι J K : Type} [Field K] {X : Reg ι}

namespace LatticeExpression

open ScalarPivot

/-! ### Badge, filters and budgets -/

variable (w : LatticeExpression J K X)

lemma valid : w.keel.Valid := by
  induction w with
  | plain l => exact Sheet.valid l
  | atop _ l _ h => exact (Sheet.valid l).join h

lemma allows (R : Type) [CommRing R] (i) : w.keel.Allows (w.posts R i) := by
  induction w with
  | plain => exact allows_one
  | atop v l s h =>
    intro c
    have g := h.join l.keel (mask R (s i)) c
    cases c <;> exact g

lemma badge : w.Badge := by
  have z : Fintype.card w.keel.C = w.size := by
    induction w with
    | plain l => exact Sheet.columns l
    | atop _ l _ h => exact (card_join ..).trans (congrArg₂ (· + ·) (Sheet.columns l) h)
  exact ⟨fun i => w.valid.kit (w.allows _ i) _, w.valid.rows_le.trans z.le, z⟩

lemma Gates.all_leaf {w : LatticeExpression J K X} {P} (h : w.Gates P) (c) :
    P (w.leafAt c).gate := by
  induction w with
  | plain l => exact Sheet.all_gate (l := l) h c
  | atop _ l _ ih => cases c; exact Sheet.all_gate h.1 _; exact ih h.2 _

lemma Filters.all_leaf {w : LatticeExpression J K X} {P} (h : w.Filters P) (c) :
    (w.filterAt c).elim True P := by
  induction w with
  | plain => trivial
  | atop _ _ _ ih => cases c; exact h.1; exact ih h.2 _

lemma Marks.scores {w : LatticeExpression J K X} {B} (h : w.Marks B) (i c) :
    |w.scores i c| ≤ B := by
  induction w with
  | plain l => exact Sheet.Marks.score (l := l) h i c
  | atop _ _ _ ih => cases c; exact h.1.score i _; exact ih h.2 _

variable [BasicTests] (b : Cable X)

section
variable [Fintype J]

lemma format {d : EvaluationScale ι} {N} (tall : w.Tall b d N) {i : ι}
    (dim : (d.step i)^2 * Real.log (Fintype.card (X i)) ≤ N * (d.R / d.k)^2)
    {l : Level} (h : d.Matches i l)
    (u : Bool) : (w.test b d.step i u).Format l (fee N) :=
  tall.stage.testFormat h dim _ tall.cardJ (w.card.le.trans tall.size) le_rfl
    (fun c => (tall.marks.scores i c).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_fee N)) d.hR.le))

variable [NumberField K]

lemma full {e : J → ℕ+} {s : Puiseux.GrowthBudget K e} {i : ι}
    (gates : w.Gates fun g => s.Carries (g i)) (step : ι → ℝ)
    (u : Bool) (q) (c) : (s.dilate 2).Full ((w.test b step i u).block q c) := by
  refine (w.badge.kit i).full_block (b := 0) (d := 1) ?_ ?_ u q c
  · intro c
    unfold posts
    cases w.filterAt c
    · exact (s.dilate 0).full_one
    · exact (s.dilate 0).full_mask _
  · rw [Puiseux.GrowthBudget.dilate_one]
    exact gates.all_leaf

lemma permit : w.Permit b where
  format := w.format b
  full := w.full b
  ready {d N} tall {i} dim {l} h {e s S} depth pit gates u := by
    refine ⟨w.format b tall dim h u, depth, ?_, w.full b gates d.step u⟩
    rw [Puiseux.GrowthBudget.pit_dilate, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left pit (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (two_le_fee N)) l.R_pos.le

end

/-! ### Transfer -/

variable (step : ι → ℝ) {i : ι}

lemma subring {A : Subring (Puiseux J K)}
    (gates : w.Gates fun g => (g i).val ∈ A.matrix ∧ ((g i)⁻¹).val ∈ A.matrix)
    (u : Bool) (q) (c) :
    (w.test b step i u).block q c ∈ A.matrix := by
  classical
  refine w.valid.over_block (g := w.columnGate i) (w.allows _ i) _ ?_ gates.all_leaf u q c
  intro c
  unfold posts
  cases w.filterAt c with
  | none => exact A.matrix.one_mem
  | some =>
    rw [Option.elim_some]
    intro x y
    rw [mask_apply]; split
    · exact A.one_mem
    · exact A.zero_mem

omit [BasicTests] in
lemma conjugate_posts (R : Type) [CommRing R] {e : Equiv.Perm (X i)}
    (filters : w.Filters fun s => ∀ x, e x ∈ s i ↔ x ∈ s i)
    (c) : w.posts R i c = (w.posts R i c).submatrix e e := by
  classical
  have f := filters.all_leaf c
  unfold posts
  generalize w.filterAt c = o at f ⊢
  cases o with
  | none => ext x y; simp [Matrix.one_apply]
  | some s =>
    ext x y
    simp only [Option.elim_some] at f ⊢
    simp [mask_apply, f]

omit [BasicTests] in
lemma map_posts {R : Type} [CommRing R] (φ : Puiseux J K →+* R)
    (c) : (w.posts (Puiseux J K) i c).map φ = w.posts R i c := by
  unfold posts
  cases w.filterAt c <;> simp [map_mask]

lemma hom {R : Type} [CommRing R] {φ ψ : Puiseux J K →+* R}
    {e : Equiv.Perm (X i)}
    (gates : w.Gates fun g =>
      (g i).val.map φ = ((g i).val.map ψ).submatrix e e)
    (filters : w.Filters fun s => ∀ x, e x ∈ s i ↔ x ∈ s i)
    (u : Bool) (q) (c) :
    ((w.test b step i u).block q c).map φ =
      (((w.test b step i u).block q c).map ψ).submatrix e e := by
  refine w.valid.maps_block (g := w.columnGate i) (g' := w.columnGate i)
    (w.allows _ i) (w.allows _ i) φ.mapMatrix
    ((reindexRingEquiv R e.symm).toRingHom.comp ψ.mapMatrix)
    ?_ gates.all_leaf u q c
  intro c
  change (w.posts _ i c).map φ = ((w.posts _ i c).map ψ).submatrix e e
  rw [map_posts, map_posts]
  exact w.conjugate_posts R filters c

variable [Fintype J]

section
variable {f : ValuationType} [CompleteSpace f.Top] {p p' : Port J K f}

omit [BasicTests] in
lemma lift_gates (h : w.Gates fun g => p.Qualified (g i)) :
    ∃ g : w.keel.C → GL (X i) ℂ, ∀ c, p.Traces (w.columnGate i c) (g c) :=
  ⟨fun c => ⟨_, _, (h.all_leaf c).forward, (h.all_leaf c).backward⟩,
    fun c => ⟨h.all_leaf c, rfl, rfl⟩⟩

lemma floats {g} (tr : ∀ c, p.Traces (w.columnGate i c) (g c))
    (u : Bool) (q) (c) :
    p.Clear ((w.test b step i u).block q c) ∧
      p.evalM ((w.test b step i u).block q c) = w.keel.block (w.posts ℂ i) g u q c := by
  refine (w.badge.kit i).floats_block (w.allows _ i) ?_ tr u q c
  intro c
  unfold posts
  cases w.filterAt c with
  | none => exact ⟨.one, p.evalM_one⟩
  | some =>
    rw [Option.elim_some, Option.elim_some]
    exact ⟨⟨p.absoluteM_mask _, by rw [Port.evalM_mask]; exact inMat_mask _ _⟩, p.evalM_mask _⟩

lemma maps {e : Equiv.Perm (X i)}
    (h : w.Gates fun g => p.Qualified (g i))
    (h' : w.Gates fun g => p'.Qualified (g i))
    (gates : w.Gates fun g =>
      p.evalM (g i).val = (p'.evalM (g i).val).submatrix e e)
    (filters : w.Filters fun s => ∀ x, e x ∈ s i ↔ x ∈ s i)
    (u : Bool) (q) (c) :
    p.evalM ((w.test b step i u).block q c) =
      (p'.evalM ((w.test b step i u).block q c)).submatrix e e := by
  obtain ⟨g, tr⟩ := w.lift_gates h
  obtain ⟨g', tr'⟩ := w.lift_gates h'
  rw [(w.floats b step tr u q c).2, (w.floats b step tr' u q c).2]
  refine w.valid.maps_block (g := g) (g' := g') (w.allows _ i) (w.allows _ i) (.id _)
    (reindexRingEquiv ℂ e.symm).toRingHom (w.conjugate_posts ℂ filters) ?_ u q c
  intro c
  rw [(tr c).2.1, (tr' c).2.1]
  exact gates.all_leaf c

end

/-! ### Stage identities -/

variable {o : Wheel} {p : Port J K o.fire} {ρ : ℝ → ℂ}

omit [BasicTests] [Fintype J] in
private lemma cards :
    Fintype.card (w.keel.Row true) = w.count + 1 :=
  Fintype.card_option

omit [BasicTests] [Fintype J] in
private lemma weight_index (z : Bool → ℝ) :
    w.weight (fun u => z (w.index u)) = w.weight z := by
  have t : w.index true = true := by unfold index; split <;> rfl
  simp only [weight, t]
  unfold index
  split
  · rfl
  · next h =>
    have : w.count = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
    simp [this]

lemma checkpoint [CompleteSpace o.fire.Top]
    (east : o.side = .east) (rounds : Rounds o.fire ρ)
    (free : w.Gates fun f => p.Free (f i))
    {g : w.keel.C → GL (X i) ℂ}
    (tr : ∀ c, p.Traces (w.columnGate i c) (g c))
    (h : w.keel.FullRank (w.posts ℂ i) (loads (w.floater i ρ o.t) g)) :
    w.Checkpoint b step i o p ρ g h := by
  have neutral (c) : o.v (g c).val.det = 1 := by
    rw [(tr c).2.1]
    exact (free.all_leaf c).det
  have no_change (u) : o.v (w.keel.reach g u).det = 1 := by
    simp [det_reach, map_prod, neutral]
  let z (u) := (w.test b step i u).reading ρ p o.price
  let L := b.layout step i
  have f := w.floats b step tr
  have costs (u) :
      o.total (h.logbook L u) / Fintype.card (X i) =
        Fintype.card (w.keel.Row u) * z u := by
    have e := h.total L o east rounds p (w.test b step i u)
      (fun q c => (f u q c).2)
    rw [no_change, Real.log_one, mul_zero, zero_div, sub_zero] at e
    exact e
  have t := costs true
  have e := costs false
  rw [← h.total_stacked, w.cards] at t
  rw [← h.total_equations] at e
  exact {
    gates := tr
    neutral := neutral
    no_change := no_change
    clear := fun _ _ _ => (f ..).1
    blocks := fun _ _ _ => (f ..).2
    stacked := t
    equations := e
    net := by
      rw [Wheel.tally, sub_div, t, e]
      exact (w.weight_index z).symm
  }

lemma pointwise [CompleteSpace o.fire.Top]
    (east : o.side = .east) (rounds : Rounds o.fire ρ)
    (free : w.Gates fun f => p.Free (f i)) :
    ∃ g h, w.Checkpoint b step i o p ρ g h := by
  obtain ⟨g,tr⟩ := w.lift_gates (free.imp fun _ e => e.qualified)
  have h : w.keel.FullRank (w.posts ℂ i) (loads (w.floater i ρ o.t) g) :=
    w.valid.independent (w.allows ℂ i)
      (fun c => (g c).isUnit.smul (Units.mk0 _ (rounds.ne _)))
  exact ⟨g, h, w.checkpoint b step east rounds free tr h⟩

/-! ### Through-cloud theorem -/

lemma backing : w.Backing b where
  setup i := w.valid.setUp (w.allows ℂ i)
  pointwise st {_ _} east _ {_} free {_} rounds := w.pointwise b st east rounds free
  through _ {C} {p} {ρ} {d} clean := by
    obtain ⟨_,stage⟩ := clean.stage
    obtain ⟨_,marks⟩ := clean.marks
    obtain ⟨r,h⟩ := clean.gates
    let := clean.complete
    let s := stage.sounding clean.trial
    have a := w.charts p clean.rounds b (stage.baseline clean.trial) marks
    have tr (i) (free : w.Gates fun f => (p i).Free (f i)) (c) :
        (p i).Traces (w.columnGate i c) (w.driver C p i c) := by
      have ec : ∀ᶠ j in C.U, (p j).Rated (C.t j) r ((w.leafAt c).gate j) :=
        h.mono fun _ k => (k.all_leaf c).rated
      exact pilot_spec ec (free.all_leaf c).qualified
    refine ⟨w.driver C p, a.rank, a.tray s, s.dabs w.keel,
      ((a.tray s).lat_pack C (s.dabs w.keel)).trans a.lat, a.lat, ?_⟩
    exact fun i free => w.checkpoint b _ (clean.east i) clean.rounds free (tr i free) _

lemma fair : w.Fair b where
  permit := w.permit b
  subring h st := w.subring b st h
  clear h st u q c := by
    obtain ⟨_,tr⟩ := w.lift_gates h
    exact (w.floats b st tr u q c).1
  hom h k st := w.hom b st h k
  maps h k v m st := w.maps b st h k v m
  price _ {C} {p} {ρ} {d} clean := by
    obtain ⟨_,_,t,a,_,through,hh⟩ := (w.backing b).through clean
    rw [← through, t.vol_lat C a]
    apply OAI.Analysis.trim_congr
    obtain ⟨_,h⟩ := clean.gates
    exact h.mono fun i k => (hh i (k.imp fun _ e => e.free)).net.symm

end LatticeExpression

public theorem FormulaTests.of_prerequisites : FormulaTests :=
  letI : BasicTests := ⟨LatticeExpression.badge⟩
  letI : ExpressionTests := { fair w b := w.fair b }
  { rudder _ := ScalarPivot.rudder, backing w b := w.backing b }

public theorem PivotClaim.of_prerequisites [OperatorBounds] [FormulaTests] : PivotClaim :=
  ⟨inferInstance, inferInstance⟩

public theorem ExpressionTests.of_prerequisites [FormulaTests] : ExpressionTests := inferInstance

public theorem BasicTests.of_prerequisites [ExpressionTests] : BasicTests := inferInstance

end OAI.NumberTheory.Transcendence.VolumeComparison

module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.PeriodBase
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rearrangement
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireEvaluation

/-!
# Semantics of the presentations through the cloud

A finite row prescription (`ScalarPivot`) used at every stage, with
columns and posts varying. One baseline wire-system per stage.
Ink and tray admissibility. `Charts` says the meaning is exactly
the indicated lattice element.

Building up with merge (projected or unprojected) and meet,
the meaning respects these operations, by our finite gluing
rules and `TensorArrays` operations.

See `Pane` and `TensorArrays` (especially Setting)
for credits as well as background.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice PeriodBounds TensorArrays Tensor Matrix Filter Topology

variable {ι : Type} {C : PriceSystem ι} {X : Reg ι}

/-- Baseline layouts with complexity bounds. -/
structure Sounding (C : PriceSystem ι) (X : Reg ι) where
  L : ∀ i, Layout ℝ (X i)
  rad : Cap C.U (fun i => (modem (L i)).rad / C.eps i)
  sites : Cap C.U (fun i => (modem (L i)).sites.card)

namespace Sounding

variable (s : Sounding C X)

@[implicit_reducible]
def wire : BoundedGenerator C.mood X.bulk X where
  gen i := Gen.pulse (s.L i)
  dim := cap_dim ..
  rad := s.rad
  sites := s.sites
  field _ := .one

abbrev baseline : Ground C X := s.wire.scroll.lat C

lemma dabs (k : ScalarPivot) :
    FitsInk C.mood _ (fun i => k.dabs (s.L i)) := by
  -- adapt FitsInk.std
  have le i : (k.dabs (s.L i)).portLayout.sites ⊆ (modem (s.L i)).sites := by
    intro y hy
    rcases (PortLayout.mem_sites ..).mp hy with rfl|h
    · exact (modem (s.L i)).zero_mem_sites
    · exact (k.allAt_dabs _).supp h
  refine ⟨s.rad.of_le (fun i => ?_), s.sites.of_le (fun i => Finset.card_le_card (le i))⟩
  refine div_le_div_of_nonneg_right ?_ (C.eps_pos i).le
  exact Finset.sup'_mono _ (le i) _

lemma clay (k : ScalarPivot) : FitsClay C.mood X.bulk (fun i => k.paper (s.L i)) where
  std := (s.dabs k).std
  size := (Cap.const (Fintype.card k.C : ℝ)).of_le fun i => by
    change (Fintype.card (Σ _ : k.C, X i) : ℝ) / Fintype.card (X i) ≤ _
    rw [div_le_iff₀ (by positivity)]
    simp [Fintype.card_sigma]
  number := ChargeScale.Polyn.const (max 1 (Fintype.card k.C))
  field i _ := s.wire.field i

end Sounding

abbrev Columns (k : ScalarPivot) (X : Reg ι) :=
  ∀ i : ι, k.C → Matrix (X i) (X i) ℂ

/-- Validity up to the choice of baseline. -/
structure Fitted (C : PriceSystem ι) (k : ScalarPivot) (post col : k.Columns X) : Prop where
  valid : k.Valid
  allows (i) : k.Allows (post i)
  over (i c) : InMat C.K (post i c)
  cols (i c) : InMat C.K (col i c)
  unit (i c) : IsUnit (col i c)

namespace Fitted

variable {k : ScalarPivot} {post col : k.Columns X}

lemma rank (a : Fitted C k post col) (i) : k.FullRank (post i) (col i) :=
  a.valid.independent (a.allows i) (a.unit i)

abbrev table (a : Fitted C k post col) (s : Sounding C X) (i) :=
  (a.rank i).table (s.L i)

lemma tray (a : Fitted C k post col) (s : Sounding C X) :
    Tray C.mood X.bulk X (a.table s) where
  clay := s.clay k
  field i := by
    have zm {A : Matrix (X i) (X i) ℂ} (z : ℤ) (h : InMat C.K A) :
        InMat C.K (z • A) := fun r c => zsmul_mem (h r c) z
    have sk : ∀ q c, InMat C.K (k.skin (post i) true q c) := by
      rintro (_|_) c
      · exact zm _ (a.over i c)
      · exact zm _ .one
    exact fun r c => (sk (k.shuffle r).1 c.1).mul (a.cols i c.1) (k.shuffle r).2 c.2

end Fitted

/-- The presentation works and through the cloud it means x. -/
structure Charts (s : Sounding C X) (k : ScalarPivot) (post col : k.Columns X)
    (x : Ground C X) : Prop extends Fitted C k post col where
  lat : (toFitted.tray s).lat C = x

/-! ### Variable matching for the binary operations -/

section

variable {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
  {k k' : ScalarPivot} (L : Layout ℝ Y)
  {post col : k.C → Matrix Y Y ℂ} {post' col' : k'.C → Matrix Y Y ℂ}

private def halves (a : k.FullRank post col) (b : k'.FullRank post' col') :
    ((k.join k').paper L).Var ≃ ((a.table L).sum (b.table L)).clay.Var where
  toFun
    | ⟨.inl c, y⟩ => ⟨⟨false, c⟩, y⟩
    | ⟨.inr c, y⟩ => ⟨⟨true, c⟩, y⟩
  invFun
    | ⟨⟨false, c⟩, y⟩ => ⟨.inl c, y⟩
    | ⟨⟨true, c⟩, y⟩ => ⟨.inr c, y⟩
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro ⟨⟨(_|_), _⟩, _⟩ <;> rfl

private lemma colors (a : k.FullRank post col) (b : k'.FullRank post' col') :
    let A := (k.join k').paper L
    let B := ((a.table L).sum (b.table L)).clay
    B.Repaint A (halves L a b) ∧ A.Repaint B (halves L a b).symm := by
  constructor
  · rintro (c|c)
    · exact ⟨⟨false, c⟩, id, .refl _, fun _ => rfl⟩
    · exact ⟨⟨true, c⟩, id, .refl _, fun _ => rfl⟩
  · rintro ⟨(_|_),c⟩
    · exact ⟨.inl c, id, .refl _, fun _ => rfl⟩
    · exact ⟨.inr c, id, .refl _, fun _ => rfl⟩

lemma repaint_merge (a : k.FullRank 1 col) (b : k'.FullRank post' col')
    (M : Matrix Y Y ℂ)
    (c : (k.join k').FullRank (Sum.elim (fun _ => M) post') (Sum.elim col col')) :
    (c.table L).Repaint ((a.table L).merge (b.table L) M) := by
  obtain ⟨ab,ba⟩ := colors L a b
  refine ⟨_, ab, ba, fun v z => ?_⟩
  simp only [FullRank.table, Tablet.sol_merge, tablet_sol, join_sol]
  rfl

lemma repaint_meet (a : k.FullRank 1 col) (b : k'.FullRank 1 col')
    (c : (k.meet k').FullRank 1 (Sum.elim col col')) :
    (c.table L).Repaint ((a.table L).meet (b.table L)) := by
  obtain ⟨ab,ba⟩ := colors L a b
  refine ⟨_, ab, ba, fun v z => ?_⟩
  simp only [FullRank.table, Tablet.meet, Tablet.sol_guardAlong, one_mulVec,
    tablet_sol, meet_sol]
  rfl

end

/-! ### Binary constructors -/

variable {s : Sounding C X} {k k' : ScalarPivot} {A : k.Columns X} {post B : k'.Columns X}

lemma Allows.join {Y R : Type} [DecidableEq Y] [CommRing R]
    {m : k'.C → Matrix Y Y R}
    (h : k'.Allows m) (k : ScalarPivot) (M : Matrix Y Y R) :
    (k.join k').Allows (Sum.elim (fun _ => M) m) := by
  rintro (c|c)
  · exact Or.inr (loose_join_left k k' c)
  · exact (h c).imp_right (loose_join_right k k')

variable [Hot] {x y : Ground C X}

lemma Charts.merge (a : Charts s k 1 A x) (b : Charts s k' post B y)
    (M : Mats X X) (h : InMats C.K M) :
    Charts s (k.join k') (fun i => Sum.elim (fun _ => M i) (post i))
      (fun i => Sum.elim (A i) (B i)) (x.merge y M) where
  valid := a.valid.join b.valid
  allows i := (b.allows i).join k (M i)
  over := by rintro i (c|c); exact h i; exact b.over i c
  cols := by rintro i (c|c); exact a.cols i c; exact b.cols i c
  unit := by rintro i (c|c); exact a.unit i c; exact b.unit i c
  lat := by
    have m := Tray.lat_merge C (a.tray s) (b.tray s) M h
    rw [a.lat, b.lat] at m
    refine Eq.trans ?_ m
    exact Tray.lat_repaint _ _ _ (.of_forall fun i => repaint_merge ..)

lemma Charts.sup (a : Charts s k 1 A x) (b : Charts s k' 1 B y) :
    Charts s (k.join k') 1 (fun i => Sum.elim (A i) (B i)) (x ⊔ y) := by
  rw [← AmbientLattice.merge_one]
  convert a.merge b 1 .one using 1
  funext i c; cases c <;> rfl

lemma Charts.inf (a : Charts s k 1 A x) (b : Charts s k' 1 B y) :
    Charts s (k.meet k') 1 (fun i => Sum.elim (A i) (B i)) (x ⊓ y) where
  valid := a.valid.meet b.valid
  allows _ := allows_one
  over _ _ := .one
  cols := by rintro i (c|c); exact a.cols i c; exact b.cols i c
  unit := by rintro i (c|c); exact a.unit i c; exact b.unit i c
  lat := by
    have m := Tray.lat_meet C (a.tray s) (b.tray s)
    rw [a.lat, b.lat] at m
    refine Eq.trans ?_ m
    exact Tray.lat_repaint _ _ _ (.of_forall fun i => repaint_meet ..)

/-! ### Single leaf -/

omit [Hot] in
private lemma single_sol_scale
    {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y] (L : Layout ℝ Y)
    (M : Matrix Y Y ℂ) (g : Surj M) (w : ℂ) (nw : w ≠ 0)
    (h : single.FullRank 1 (fun _ => w • M)) (v z) :
    (h.table L).Sol v z ↔
      (((Tablet.single (Gen.pulse L)).push M g).scale w nw).Sol v z := by
  simp only [FullRank.table, tablet_sol, single_sol, Tablet.scale,
    Tablet.sol_push, Tablet.sol_single, exists_eq_left', smul_mulVec, one_mulVec]
  rfl

lemma charts_single (s : Sounding C X)
    (g : Twist (X.safe C.mood) (X.safe C.mood))
    (w : ι → ℂ) (nw : ∀ i, w i ≠ 0) (ow : ∀ i, w i ∈ C.K)
    {r : ℝ} (h : Tendsto (fun i => C.t i * Real.log (C.v (w i))) C.U (𝓝 r)) :
    Charts s single 1 (fun i _ => w i • g.mat i) (shift (g.move C s.baseline) r) where
  valid := single_valid
  allows _ := allows_one
  over _ _ := .one
  cols i _ := (g.field i).csmul (ow i)
  unit i _ := IsUnit.smul (Units.mk0 _ (nw i))
    (Matrix.mulVec_surjective_iff_isUnit.mp (g.surj i))
  lat := by
    rw [Sounding.baseline, ← Tray.lat_single, ← Tray.lat_move, ← Tray.lat_scale _ _ w nw ow h]
    apply Tray.lat_eq_of_sol
    exact .of_forall fun i => ⟨rfl, heq_of_eq (funext fun _ =>
      funext fun _ => propext (single_sol_scale ..))⟩

lemma Charts.volume {post : k.Columns X}
    (a : Charts s k post A x) :
    vol x = OAI.Analysis.trim C.U (fun i =>
      (C.wheel i).tally ((a.rank i).pack (s.L i)) / Fintype.card (X i)) :=
  (congrArg vol a.lat).symm.trans ((a.tray s).vol_lat C (s.dabs k))

end OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

/-! ### Scored expressions -/

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice PeriodBounds TensorArrays Tensor Matrix Filter Topology ScalarPivot

variable {ι J K : Type} [Field K] [Fintype J]
  {C : PriceSystem ι} {X : Reg ι} {s : Sounding C X}

namespace ScoredGateTerm

variable (C) (p : ι → Port J K C.fire) (ρ : ℝ → ℂ) (l : ScoredGateTerm J K X)

/-- Column values from the pilot. -/
abbrev driver (i : ι) (c : l.keel.C) :=
  hereGL (pilot C.mood p X (l.leafAt c).gate) i

abbrev load : l.keel.Columns X :=
  fun i => loads (fun c => ρ ((l.leafAt c).score i / C.t i)) (driver C p l i)

variable [OperatorBounds] {C ρ}

lemma charts (rounds : Rounds C.fire ρ) (b : Cable X)
    (base : s.baseline = (b.eval C).val)
    {B : ℝ} (marks : l.Marks B) :
    Charts s l.keel 1 (load C p ρ l) (sem C p b l).val := by
  unfold sem
  induction l with
  | leaf a h =>
    rcases a with ⟨g,z⟩
    have e : Tendsto z C.U (𝓝 (limUnder C.U z)) := by
      refine tendsto_score (B := B) (.of_forall fun i => ?_)
      exact le_trans (le_add_of_nonneg_right (abs_nonneg h)) (marks i)
    have r := charts_single s (pilot C.mood p X g).toTwist
      (fun i => ρ ((z i + h) / C.t i)) (fun _ => rounds.ne _) (fun _ => (rounds _).1)
      (rounds.tendsto (m := C.mood) (e.add_const h))
    rw [base] at r
    rw [Sheet.play_leaf]
    exact r
  | sup m n hm hn =>
    have e : load C p ρ (.sup m n) =
        fun i => Sum.elim (load C p ρ m i) (load C p ρ n i) := by
      funext i c; cases c <;> rfl
    rw [Sheet.play_sup, e]
    exact (hm marks.1).sup (hn marks.2)
  | inf m n hm hn =>
    have e : load C p ρ (.inf m n) =
        fun i => Sum.elim (load C p ρ m i) (load C p ρ n i) := by
      funext i c; cases c <;> rfl
    rw [Sheet.play_inf, e]
    exact (hm marks.1).inf (hn marks.2)

end ScoredGateTerm

namespace LatticeExpression

variable (w : LatticeExpression J K X) (C) (p : ι → Port J K C.fire) (ρ : ℝ → ℂ)

abbrev driver (i : ι) (c : w.keel.C) :=
  hereGL (pilot C.mood p X (w.leafAt c).gate) i

abbrev load : w.keel.Columns X :=
  fun i => loads (w.floater i ρ (C.t i)) (w.driver C p i)

variable [OperatorBounds] {C ρ}

lemma charts (rounds : Rounds C.fire ρ) (b : Cable X)
    (base : s.baseline = (b.eval C).val)
    {B : ℝ} (marks : w.Marks B) :
    Charts s w.keel (w.posts ℂ) (w.load C p ρ) (w.sem C p b) := by
  induction w with
  | plain l => exact ScoredGateTerm.charts p l rounds b base marks
  | atop w l f hw =>
    have e : (w.atop l f).load C p ρ =
        fun i => Sum.elim (ScoredGateTerm.load C p ρ l i) (w.load C p ρ i) := by
      funext i c; cases c <;> rfl
    have m : (w.atop l f).posts ℂ =
        fun i => Sum.elim (fun _ => mask ℂ (f i)) (w.posts ℂ i) := by
      funext i c; cases c <;> rfl
    rw [e, m]
    exact (ScoredGateTerm.charts p l rounds b base marks.1).merge (hw marks.2)
      (fun i => mask ℂ (f i)) (fun _ => inMat_mask _ _)

end LatticeExpression

/-! ### Static information -/

namespace Sheet

variable {α : Type*}

lemma valid (l : Sheet ι α) : l.keel.Valid := by
  induction l with
  | leaf => exact single_valid
  | sup _ _ a b => exact a.join b
  | inf _ _ a b => exact a.meet b

lemma columns (l : Sheet ι α) : Fintype.card l.keel.C = l.size := by
  induction l with
  | leaf => exact card_single
  | sup _ _ a b => exact (card_join ..).trans (congrArg₂ (· + ·) a b)
  | inf _ _ a b => exact (card_meet ..).trans (congrArg₂ (· + ·) a b)

lemma all_leafAt {l : Sheet ι α} {P : α × (ι → ℝ) → ℝ → Prop}
    (h : l.All P) (c : l.keel.C) :
    P ((l.leafAt c).gate, (l.leafAt c).tag) (l.leafAt c).extra := by
  induction l with
  | leaf => exact h
  | sup _ _ a b => cases c; exact a h.1 _; exact b h.2 _
  | inf _ _ a b => cases c; exact a h.1 _; exact b h.2 _

lemma all_gate {l : Sheet ι α} {P : α → Prop}
    (h : l.All fun a _ => P a.1) (c : l.keel.C) : P (l.leafAt c).gate :=
  all_leafAt h c

lemma Marks.score {l : Sheet ι α} {B} (h : l.Marks B) (i : ι) (c : l.keel.C) :
    |(l.leafAt c).score i| ≤ B :=
  (abs_add_le ..).trans (all_leafAt h c i)

end Sheet

lemma ScoredGateTerm.traces_driver
    (l : ScoredGateTerm J K X) [CompleteSpace C.fire.Top]
    {p : ι → Port J K C.fire} {r}
    (h : l.All fun a _ => ∀ᶠ i in C.U, (p i).Rated (C.t i) r (a.1 i)) :
    ∀ᶠ i in C.U, ∀ c : l.keel.C, (p i).Traces ((l.leafAt c).gate i) (driver C p l i c) := by
  refine eventually_all.mpr fun c => ?_
  have k : ∀ᶠ i in C.U, (p i).Rated (C.t i) r ((l.leafAt c).gate i) :=
    Sheet.all_leafAt h c
  exact k.mono fun i t => pilot_spec k t.qualified

end OAI.NumberTheory.Transcendence.VolumeComparison

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds TensorArrays ScalarPivot OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice

variable {ι : Type} {X : Reg ι} {d : EvaluationScale ι} {b : Cable X} {N : ℕ}
  [OperatorBounds] {C : PriceSystem ι}

@[implicit_reducible]
def EvaluationScale.Stage.sounding (h : d.Stage N b) (trial : d.Trial C) :
    Sounding C X where
  L := b.layout d.step
  rad := (h.pulse C.mood trial.step).rad
  sites := (h.pulse C.mood trial.step).sites

lemma EvaluationScale.Stage.baseline (h : d.Stage N b) (trial : d.Trial C) :
    (h.sounding trial).baseline = (b.eval C).val :=
  h.lat_pulse trial

end OAI.NumberTheory.Transcendence.VolumeComparison

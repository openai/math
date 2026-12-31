module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Recorder
public import OAI.NumberTheory.Langlands.LatticeModifications.Convex

/-!
# Pressure paths on a recorder

As for ordinary Program.Plays: convexity at array level via snapshots of their
offer paths; rank bounds via tails on envelope pairs, since secants transfer from
scalar-envelope rank differences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Campaign Trial _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {a : Trial w} {Ω : Type} [MeasurableSpace Ω] {x : Assay a.Pose Ω} {f : Fleet R p}

namespace Recorder

variable {D : Recorder x f}

lemma path {b : ℝ → Price a.Pose} {q : ℝ → a.Sky → ℝ}
    (g : ∀ t, D.Plays (b t) (q t))
    (shift : ∀ t u y, b (t-u) y = b t y - u)
    (z : x.arrays a.U.f) (e) :
    IsOfferPath fun t => (D.book e).take (rollTab (b t) z.val) where
  isLower := fun _ _ _ _ => trivial
  lower_eq t _ u hu := by
    rw [← ((g t).files e z).take_sub hu]
    apply le_antisymm
    · refine (((g t).files e z).sub hu).take_mono ((g _).files e z)
        (.of_forall fun y _ => ?_)
      by_cases hy : y.2 ∈ z.val y.1
      · simp [rollTab, hy, shift]
      · simp [rollTab, hy, hu]
    · refine ((g _).files e z).take_mono (((g t).files e z).sub hu)
        (.of_forall fun y => ?_)
      by_cases hy : y.2 ∈ z.val y.1 <;> simp [rollTab, hy, shift]

variable {b c : Price a.Pose} {q s : a.Sky → ℝ}

/-- Plays also after shaving by an arbitrary (possibly negative) t. -/
structure Line (D : Recorder x f) (b : Price a.Pose) (q : a.Sky → ℝ) : Prop where
  shave (t : ℝ) : D.Plays (fun y => b y - t) (fun y => q y - t)

lemma Line.plays (g : D.Line b q) : D.Plays b q := by simpa using g.shave 0

variable (g : D.Line b q) (k : D.Plays c s)
include g k

lemma Line.pair t :
    D.Plays (Assay.mixed b c t) (fun y => max (s y) (q y - t)) :=
  k.merge (g.shave t)

lemma Line.relative (r) : x.Relative a.U.f r b c :=
  D.recording.meter.relative r (g.plays.regular r) (k.regular r)
    (fun t => (g.pair k t).regular r)

lemma Line.nonneg (r) (t) : 0 ≤ x.difference a.U.f r b c t := by
  have := a.ci
  exact sub_nonneg.mpr (D.recording.meter.compare r k.signal (g.pair k t).signal
    (fun e => rk_mono ((k.forms e).mono ((g.pair k t).forms e) (fun _ _ => le_max_left ..))))

lemma Line.convex (z : x.arrays a.U.f) (e) :
    ConvexOn ℝ Set.univ (fun t => dial a.U x (Assay.mixed b c (-t)) z e) := by
  have h := path (fun t => g.shave (-t)) (by intros; ring) z e
  let C := (D.book e).take (rollTab c z.val)
  refine ((h.convexOn_gap C).add (convexOn_const (rk C) convex_univ)).congr ?_
  intro t _
  have tab : rollTab (Assay.mixed b c (-t)) z.val =
      fun y => max (rollTab c z.val y) (rollTab (fun x => b x - -t) z.val y) := by
    funext y
    by_cases hy : y.2 ∈ z.val y.1 <;> simp [rollTab, Assay.mixed, hy]
  dsimp only [Pi.add_apply]
  rw [(g.pair k (-t)).dial_eq, tab, (k.files e z).take_max ((g.shave _).files e z),
    gap_eq, sub_add_cancel, sup_comm]

lemma Line.rank (r) {u d : ℝ}
    (tail : ∀ e, TailLE (a.purse (D.book e) (fun y => q y - u))
      (a.purse (D.book e) s) d) :
    x.Rank a.U.f r b c u d := by
  have := a.ci
  refine D.recording.meter.rank r (fun t => (g.pair k (-t)).signal)
    (g.convex k) (fun t ht e => ?_)
  have f := (g.shave u).forms e
  have shift : (fun y => max (s y) (q y - -(-u-t))) =
      fun y => max (s y) (q y - u - t) := by
    funext y
    rw [neg_sub, sub_neg_eq_add, add_comm, sub_add_eq_sub_sub]
  unfold value Trial.purse
  rw [neg_neg, shift, ((k.forms e).max f).env, ((k.forms e).max (f.lower ht.le)).env]
  simpa only [clip, gap_eq, sub_sub_sub_cancel_right, sup_comm _ (a.purse (D.book e) s)]
    using tail e t ht

omit g k

lemma upper (flat : ∀ t, D.Plays (fun _ => t) (fun _ => t))
    (r) {d : ℝ} (tail : ∀ t e, TailLE (a.purse (D.book e) (fun _ => t)) ⊥ d) :
    x.Upper a.U.f r d := by
  have := a.ci
  intro t
  refine ⟨(flat t).regular r, rank_bound
    (D.recording.meter.convex r (fun u => (flat u).signal) (fun z e => ?_))
    (fun u hu => D.recording.meter.transfer r
      (flat t).signal (flat (t-u)).signal (fun e => ?_))⟩
  · refine ((path flat (fun _ _ _ => rfl) z e).convexOn_gap ⊥).congr ?_
    intro v _
    dsimp only
    rw [(flat v).dial_eq, gap_eq, sup_bot_eq, Snapshot.rk_bot, sub_zero]
  · unfold value Trial.purse
    rw [(((flat _).forms e).lower hu.le).env]
    simpa only [clip, gap_eq, sub_sub_sub_cancel_right, sup_bot_eq] using tail t e u hu

end Recorder
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

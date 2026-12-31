module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Frequency
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Naturality

/-!
# Display: the paint and glass of a calibrated tower

The ruler is all projection-coherent tuples of optics. Optimization
within those tuples is possible: the optimizer itself is optical
and natural across widths.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Sector

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
  [LengthComplete R.G]
  {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}

/-- An optimal coating at one unit-width tape, for extracting scenes. -/
structure Studied (w : Paint r Trial) (t : SlotTape R L Trial) (q : Probe L)
    (P : PrimePlaces R) (s : Signal) (I : A → t.base.Cut) : Prop extends
    informed : t.Informed q P s.good (w.mass ⊤),
    calibrated : t.Calibrated P s where
  coat : Coating w t I
  unit : t.width = 1
  one : t.mult = 1
  unitSeconds : UnitSeconds (w.mass ⊤)
  bot : I ⊥ = ⊥
  top : I ⊤ = ⊤
  mass (x) {u} : MeasurableSet u → (w.mass x).real u = t.info q u (I x)
  optimal (l : Layer A) {u} (hu : MeasurableSet u) (m : ℝ) :
    ∃ x ∈ Icc l.lo l.hi, I x = Delta.opt (t.info q u) (I l.lo) (I l.hi) m

/-- Setup hypotheses. One fixed studied box, for representing incidence
as actual measures. -/
structure Display (P : PrimePlaces R) (s : Signal) (L : ℝ) where
  T : ℕ → SlotTape R L Trial
  q : Probe L
  σ : Measure Trial
  tower : SlotTower P s.good T σ
  cheap (n) : (T n).UniformCheap σ q
  calibrated (n) : (T n).Calibrated P s
  unit : UnitSeconds σ
  theory : q.Theory P s.good
  v (n) : (T n).Informed q P s.good σ
  sV : s.Valid
  b : Box L
  fit : b.mass < (T 0).width

namespace Display

variable (d : Display P s L)

private theorem narrow : (d.T 0).width = 1 := by simpa using d.tower.width 0

def Tuples :=
  { I : ∀ n, (d.T n).base.Cut // (∀ n, (d.T n).Optic (I n)) ∧
    ∀ n m f, (d.T m).Projects (d.T n) f →
      (d.T m).Agrees (d.T n) f (I m) (I n) }
deriving PartialOrder

instance : BoundedOrder d.Tuples where
  bot := ⟨fun _ => ⊥, fun n => (d.T n).optic_bot, fun _ _ _ _ => SlotTape.agrees_bot⟩
  top := ⟨fun _ => ⊤, fun n => (d.v n).optic_top, fun _ _ _ h => h.agrees_top⟩
  bot_le _ _ := bot_le
  le_top _ _ := le_top

private theorem info (x : d.Tuples) (n) {u} (hu : MeasurableSet u) :
    (d.T n).info d.q u (x.1 n) / (d.T n).width = (d.T 0).info d.q u (x.1 0) := by
  rw [← div_one ((d.T 0).info ..), ← d.narrow]
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨_,hf⟩ := d.tower.projects (Nat.zero_lt_succ n)
    exact hf.info_density_eq d.theory (d.v _) (d.v _) (x.2.1 _) (x.2.1 _)
      (x.2.2 _ _ _ hf) hu

private theorem rank (x : d.Tuples) (n) :
    rk (x.1 n) = (d.T n).width * rk (x.1 0) := by
  have e := d.info x n .univ
  rw [(d.v _).info_univ,(d.v _).info_univ] at e
  rw [← e,mul_div_cancel₀ _ (d.v n).width_pos.ne']

def ruler : Ruler d.Tuples where
  cut x := rk (x.1 0)
  strict := by
    intro x y h
    by_contra! hr
    apply h.ne
    apply Subtype.ext
    funext n
    exact eq_of_le_of_rk_ge (h.le n) (by
      rw [d.rank y n,d.rank x n]
      exact mul_le_mul_of_nonneg_left hr (d.v n).width_pos.le)
  bot := Sb.rk_bot _
  top := by
    change rk (⊤ : (d.T 0).base.Cut) = _
    rw [(d.v 0).rk_top, d.narrow, d.tower.mult, one_mul]


private theorem opt (l : Layer d.Tuples) {u} (hu : MeasurableSet u) (m : ℝ) :
    ∃ x ∈ Icc l.lo l.hi, x.1 0 = Delta.opt ((d.T 0).info d.q u) (l.lo.1 0) (l.hi.1 0) m := by
  let y n := Delta.opt ((d.T n).info d.q u) (l.lo.1 n) (l.hi.1 n) m
  have h n := ((d.v n).gain u).opt_mem (l.lt.le n) m
  refine ⟨⟨y,?_,?_⟩, ⟨fun n => (h n).1, fun n => (h n).2⟩, rfl⟩
  · exact fun n => ((d.v n).optical hu).optic_opt (d.v n).valid
      (l.lo.2.1 n) (l.hi.2.1 n) (l.lt.le n) m
  · intro n k f hf
    exact hf.opt_agrees d.theory (d.v _) (d.v _) hu (l.lo.2.1 _) (l.hi.2.1 _)
      (l.lt.le _) (l.lo.2.1 _) (l.hi.2.1 _) (l.lt.le _) (l.lo.2.2 _ _ _ hf)
      (l.hi.2.2 _ _ _ hf) m

private def ink (x : d.Tuples) :=
  (d.b.mass⁻¹).toNNReal •
    (((d.T 0).mark d.b).restrict (x.1 0 ⊓ (d.T 0).slot d.b)).measure

private theorem ink_mono : Monotone d.ink := by
  intro x y h
  unfold ink
  intro u
  rw [Measure.smul_apply,Measure.smul_apply]
  exact mul_le_mul_right (PMeter.measure_le (((x.2.1 _).splits d.fit).restrict_mono
    ((y.2.1 _).splits d.fit) (inf_le_inf_right _ (h 0))) u) _

private instance (x : d.Tuples) : IsFiniteMeasure (d.ink x) := by
  unfold ink; infer_instance

variable [Arith.Excess R] [Arith.IsDense R] [∀ p, (P.spec p).Good]

private theorem ink_mass (x : d.Tuples) {u} (hu : MeasurableSet u) :
    (d.ink x).real u = (d.T 0).info d.q u (x.1 0) := by
  rw [ink,measureReal_nnreal_smul_apply,
    Real.coe_toNNReal _ (inv_nonneg.mpr d.b.mass_pos.le), PMeter.measureReal_apply _ hu,
    ((x.2.1 0).splits d.fit).cell_restrict,inf_assoc,
    inf_eq_right.mpr ((d.v _).cell_le d.fit u), Sb.rk_bot, sub_zero, ← SlotTape.count,
    (d.calibrated 0).density (d.v _) d.sV d.unit (x.2.1 0) hu _ d.fit, d.info x _ hu,
    inv_mul_cancel_left₀ d.b.mass_pos.ne']

private theorem ink_top : d.ink ⊤ = d.σ := by
  have := (d.v 0).prob
  ext u hu
  apply of_real
  rw [d.ink_mass ⊤ hu]
  change (d.T 0).info d.q u ⊤ = _
  rw [(d.v 0).info_top hu,(d.v 0).rank,d.narrow,d.tower.mult,one_mul,one_mul]


theorem studies :
    ∃ w : Paint d.ruler Trial, HasGlass s P w False ∧
      Studied w (d.T 0) d.q P s (fun x => x.1 0) := by
  have tot x : d.ink x univ = ENNReal.ofReal (d.ruler.cut x) := by
    rw [← ofReal_measureReal (measure_ne_top (d.ink x) _), d.ink_mass x .univ, (d.v _).info_univ]
    rfl
  let w : Paint d.ruler Trial := ⟨d.ink,d.ink_mono,tot⟩
  have e : w.mass ⊤ = d.σ := d.ink_top
  have coat n : Coating w (d.T n) (fun x => x.1 n) := by
    refine ⟨fun x => x.2.1 n, fun _ _ h => h n, fun x => d.rank x n, ?_⟩
    intro x B fit u hu
    change (d.T n).count .. = B.mass * (d.ink x).real u
    rw [(d.calibrated n).density (d.v _) d.sV d.unit (x.2.1 n) hu B fit,
      d.ink_mass x hu, d.info x n hu]
  refine ⟨w, ⟨L,d.q,d.T,fun n x => x.1 n,?_,False.elim⟩, ?_⟩
  · refine ⟨e.symm ▸ d.tower, (d.v 0).probe, fun n => e.symm ▸ d.cheap n, fun n _ hε => ?_, coat, ?_⟩
    · exact (d.calibrated n).accurate _ hε
    · intro n m h
      obtain ⟨f,v⟩ := d.tower.projects h
      exact ⟨f,v,fun x => x.2.2 n m f v⟩
  · exact ⟨e.symm ▸ d.v 0, d.calibrated 0, coat 0, d.narrow, d.tower.mult 0,
      e.symm ▸ d.unit, rfl,rfl,d.ink_mass,d.opt⟩

end Display
end Sector
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Scale
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Counts

/-!
# Limit section lengths and degrees

For a measured pack we average per-bin ranks, scores and counts.
Among other things, this produces solution profiles for each fixed
further history. Later we identify them with those of the output.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

def length (X : P.Cuts) := P.scale.score fun i => (P.b i).wt (X i)

def degree (B : P.Hist) (X : P.Cuts) :=
  P.scale.score fun i => (P.b i).score (P.run B i) (X i)

def count (B : P.Hist) (X : P.Cuts) (w : ℝ) :=
  P.scale.score fun i => (P.b i).count (P.run B i) (X i) w

@[simp] theorem length_hi : P.length P.hi = 1 := P.reads_mass.score

variable {P} {X Y : P.Cuts} {B : P.Hist} {m : Move D.K P.Cuts}

theorem Good.rank (h : P.Good X) :
    P.scale.Reads (fun i => (P.b i).wt (X i)) (P.length X) :=
  (P.reads_mass.bound.mono (fun i => (h i).wt_nonneg) (fun i => (h i).wt_le)).reads

theorem Bounded.reads0 (h : P.Bounded X) :
    P.scale.Reads (fun i => (P.b i).score [] (X i)) (P.degree [] X) :=
  ((P.bound_iff_of_nonpos (fun i => (h.fine i).score_nil_nonpos)).mpr h.bound).reads


theorem Bounded.reads (h : P.Bounded X) (B) :
    P.scale.Reads (fun i => (P.b i).score (P.run B i) (X i)) (P.degree B X) := by
  have a := (h.reads0.sub (h.good.rank.const_mul B.cost)).bound
  refine (a.between P.scale.bound_zero ?_ (fun i => (h.fine i).score_nonpos _)).reads
  intro i
  simpa only [P.cost_run] using (h.good i).score_lower (P.run B i)

theorem bounded_of_lower (hx : ∀ i, (P.b i).Fine (X i))
    {f : P.I → ℝ} (hf : P.scale.Bound f) (hl : ∀ i, f i ≤ (P.b i).score [] (X i)) :
    P.Bounded X := by
  have hn i := (hx i).score_nil_nonpos
  exact ⟨hx,(P.bound_iff_of_nonpos hn).mp (hf.between P.scale.bound_zero hl hn)⟩

variable (P)

theorem bounded_lo : P.Bounded P.lo :=
  bounded_of_lower (fun i => (P.b i).fine_low) P.scale.bound_zero
    fun i => ((P.b i).score_lo []).ge

theorem bounded_hi : P.Bounded P.hi :=
  bounded_of_lower (fun i => (P.b i).fine_high) P.reads_mesh.bound.neg
    fun i => (P.b i).score_hi_nil

theorem degree_nil_hi : P.degree [] P.hi = 0 := by
  have h := P.bounded_hi.reads0
  refine le_antisymm (h.le P.scale.reads_zero (fun i => (P.b i).fine_high.score_nil_nonpos)) ?_
  simpa using P.reads_mesh.neg.le h (fun i => (P.b i).score_hi_nil)


variable {P}

theorem degree_cons_hi (hm : P.Good m.X) (B) :
    P.degree (m :: B) P.hi = P.degree B P.hi - m.cost * (1 - P.length m.X) :=
  (((P.bounded_hi.reads B).sub ((P.reads_mass.sub hm.rank).const_mul m.cost)).congr fun i =>
    ((P.b i).score_hi_cons (m := m.map (fun X : P.Cuts => X i)) (hm i) (P.run B i)).symm).score

namespace Valid

variable (h : P.Valid B)
include h

theorem reads (hx : P.Good X) (w) :
    P.scale.Reads (fun i => (P.b i).count (P.run B i) (X i) w) (P.count B X w) :=
  ((P.reads_mass.const_mul _).bound.mono
    (fun i => FS.Bin.count_nonneg (hx i).lo _ _)
    (fun i => (FS.Bin.count_le_value (hx i).hi _ _).trans ((h.run i).value_upper w))).reads

theorem reads_hi (w) :
    P.scale.Reads (fun i => (P.b i).value (P.run B i) w) (P.count B P.hi w) :=
  h.reads P.good_hi w

theorem count_hi {w} (hw : B.cost < w) : P.count B P.hi w = P.degree B P.hi + w := by
  refine (h.reads_hi w).unique ?_
  conv_rhs => rw [← mul_one w]
  refine ((P.bounded_hi.reads B).add (P.reads_mass.const_mul w)).congr' ?_
  filter_upwards [P.fine_mesh (sub_pos.mpr hw)] with i hi
  exact ((h.run i).value_final (by rw [P.cost_run]; linarith)).symm


theorem lower (hx : P.Bounded X) (w) :
    P.degree B X + max w 0 * P.length X ≤ P.count B X w :=
  ((hx.reads B).add (hx.good.rank.const_mul _)).le (h.reads hx.good w)
    (fun i => (h.run i).count_lower (hx.fine i) w)

theorem upper (hx : P.Bounded X) (w) : P.count B X w ≤ max w 0 * P.length X :=
  (h.reads hx.good w).le (hx.good.rank.const_mul _)
    (fun i => (h.run i).count_upper (hx.fine i) w)

theorem nonneg (hx : P.Good X) (w) : 0 ≤ P.count B X w :=
  (h.reads hx w).nonneg (fun i => FS.Bin.count_nonneg (hx i).lo _ _)
/-
We won't need exactness of degree asymptotics on arbitrary
bounded cuts; we do need asymptotically exact *increments*.
-/
theorem slope (hx : P.Bounded X) {v w} (hv : 0 ≤ v) (hw : v ≤ w) :
    P.count B X w ≤ P.count B X v + (w - v) * P.length X :=
  (h.reads hx.good w).le ((h.reads hx.good v).add (hx.good.rank.const_mul _))
    (fun i => (h.run i).count_slope (hx.fine i) hv hw)


theorem asymptote (hx : P.Bounded X) :
    ∃ r, Tendsto (fun w => P.count B X w - w * P.length X) atTop (𝓝 r) := by
  let f w := P.count B X w - w * P.length X
  let g w := f (max w 0)
  have bound : BddBelow (Set.range g) := by
    refine ⟨P.degree B X, ?_⟩
    rintro _ ⟨w,rfl⟩
    apply le_sub_iff_add_le.mpr
    simpa using h.lower hx (max w 0)
  have anti : Antitone g := by
    intro x y le
    have k := h.slope hx (le_max_right x 0) (max_le_max le (le_refl 0))
    dsimp only [g,f]
    linear_combination k
  refine ⟨_,(tendsto_atTop_ciInf anti bound).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with w hw
  simp [g,f,max_eq_left hw]

theorem hit {w} (hw : 0 ≤ w) :
    ∃ X, P.Bounded X ∧
      P.count B P.hi w = P.degree B X + w * P.length X ∧ P.count B X w = P.count B P.hi w := by
  choose X hx e sec using fun i => (h.run i).hit hw
  have g : P.Good X := fun i => (hx i).good
  have bd : P.Bounded X := by
    refine bounded_of_lower hx (g.rank.const_mul w).bound.neg ?_
    intro i
    refine le_trans ?_ ((g i).score_le (P.run B i))
    rw [neg_le_iff_add_nonneg, ← e i]
    exact (P.b i).value_nonneg ..

  refine ⟨X,bd,((h.reads_hi w).congr e).unique
    ((bd.reads B).add (g.rank.const_mul w)),(h.reads g w).unique ((h.reads_hi w).congr ?_)⟩
  intro i
  simp only [FS.Bin.value, FS.Bin.count, sec]

end Valid

variable (P) in
@[simp] theorem count_nil (w) : P.count [] P.hi w = max w 0 := by
  have l := P.valid_nil.lower P.bounded_hi w
  rw [P.degree_nil_hi,zero_add] at l
  simpa using (P.valid_nil.upper P.bounded_hi w).antisymm l

end Pack
end OAI.NumberTheory.ShaFiniteness

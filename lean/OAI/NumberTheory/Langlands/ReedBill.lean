module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.CrossBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs
import OAI.NumberTheory.Langlands.Generators
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Transferring a depth triangle

Over a common step base f we compare two profiles through
a triangle: one profile held fixed, the other running from f to f+a
according to a ramp. Even though the pairing need not include a literal
ramp with a vertical side carrying the base, this class of comparisons
is preserved. Encode the difference above f by a tapered ramp with
support restricted to that of a. Now boosting any ramp on f suffices
(`Prism.AlsoInto`).
-/

@[expose] public section

open Set
open scoped NNReal

namespace OAI.NumberTheory.Langlands.Profile

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Finite G]
  {f a : Profile G}

/-- Compare on the support of the second profile. -/
lemma Step.ratio (hf : f.Step) (ha : a.Step) :
    ∃ c : ℝ≥0, ∀ z, 0 < a z → f z ≤ c * a z := by
  let R (g : G) (t : ℝ) :=
    f (Multiplicative.ofAdd t, g) / a (Multiplicative.ofAdd t, g)
  have h (g : G) : Langlands.Step (R g) :=
    (hf.section_step g).map₂ (ha.section_step g) (· / ·)
  obtain ⟨c,hc⟩ := (finite_iUnion fun g => (h g).finite_range).bddAbove
  use c.toNNReal
  rintro ⟨t,g⟩ hp
  refine (div_le_iff₀ hp).mp (le_trans (hc ?_) (by rw [Real.coe_toNNReal']; exact le_max_left ..))
  exact mem_iUnion.mpr ⟨g,t.toAdd,rfl⟩

lemma Step.offset (hf : f.Step) (ha : a.Step) :
    ∃ (g : Profile G) (c : ℝ≥0), g.Step ∧ g ≤ c • a ∧ ∀ t : ℝ, 0 ≤ t →
      f ⊔ (g - t.toNNReal • a) = f + (1-t).toNNReal • a := by
  obtain ⟨c,hc⟩ := (hf.add ha).ratio ha
  refine ⟨(f + a) ⊓ c • a, c, (hf.add ha).inf (ha.smul c), inf_le_right, ?_⟩
  intro t ht
  ext z
  simp only [sup_apply, sub_apply, inf_apply, smul_apply, Real.coe_toNNReal', max_eq_left ht]
  rcases (show 0 ≤ a z from a.nonneg z).eq_or_lt with he|he
  · simp [← he]
  rw [inf_eq_left.mpr (hc z he), ← sup_assoc,
    sup_eq_left.mpr (le_sup_of_le_left (show 0 ≤ f z from f.nonneg z)), add_apply, add_apply, smul_apply,
    Real.coe_toNNReal', max_mul_of_nonneg _ _ he.le, zero_mul, add_max, add_zero,
    max_comm _ (f z), sub_mul, one_mul, add_sub_assoc]

end OAI.NumberTheory.Langlands.Profile

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {K : GField} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {D : Reed K L} {R : Prism L o}
  {f a : Profile K.G} {r w k : ℝ} {u : L}

/-- Through all scaled durations. Tests t ≥ k too; there the source is just f. -/
def Through (D : Reed K L) (R : Prism L o) (f a : Profile K.G) (u : L) (k : ℝ) : Prop :=
  ∀ t, 0 < t →
    R.strip 0 t (D.slot (f + (1 - t/k).toNNReal • a)) ≤ R.strip 0 t u

lemma through_iff (hD : D.Valid r w) (hf : f.Step) (ha : a.Step) {g : Profile K.G} (hg : g.Step)
    {c : ℝ≥0} (hc : g ≤ c • a)
    (h : ∀ t : ℝ, 0 ≤ t → f ⊔ (g - t.toNNReal • a) = f + (1-t).toNNReal • a)
    (hk : 0 < k) :
    D.Through R f a u k ↔
      R.AlsoInto (D.slot f) ((D.taper g a).scale k) u := by
  unfold Through Prism.AlsoInto
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [Score.ge_scale _ hk, hD.ge_taper hg ha hc (div_pos ht hk),
    ← hD.sup hf (hg.sub (ha.smul _)), h _ (div_pos ht hk).le]

section
omit [CutOK L]

lemma through_of (hbase : D.slot f ≤ u) (hk : 0 < k)
    (h : ∀ t, 0 < t → t < k →
      R.strip 0 t (D.slot (f + (1 - t/k).toNNReal • a)) ≤ R.strip 0 t u) :
    D.Through R f a u k := by
  intro t ht
  rcases lt_or_ge t k with ht'|ht'
  · exact h t ht ht'
  rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hk).mpr (by simpa))), zero_smul,
    add_zero]
  exact R.strip_mono _ _ hbase

/-- Recover all shallower depths and smaller thicknesses. -/
lemma Through.strip_le (h : D.Through R f a u k)
    (hD : D.Valid r w) (hf : f.Step) (ha : a.Step)
    {x : Profile K.G} (hx : x.Step) (t : ℝ)
    (hle : 0 < t → x ≤ f + (1 - t/k).toNNReal • a) :
    R.strip 0 t (D.slot x) ≤ R.strip 0 t u := by
  rcases lt_or_ge 0 t with ht|ht
  · exact (R.strip_mono _ _ (hD.mono hx (hf.add (ha.smul _)) (hle ht))).trans (h t ht)
  rw [R.strip_le_case ht, R.strip_le_case ht]

end

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {e : Y}
  {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
  {E : Reed K M} {S : Prism M e} {r' w' : ℝ} {v : M}
  [RankCC X] [RankCC Y]
  {p : ScorePair L M}

/-- Transfer of all depth crossings over an arbitrary step base. -/
theorem Sync.through (h : D.Sync E p) (hD : D.Valid r w) (hE : E.Valid r' w')
    (hb : p.Bills R.bill S.bill) (hu : p.cut u v)
    (hf : f.Step) (ha : a.Step) (hk : 0 < k) :
    D.Through R f a u k ↔ E.Through S f a v k := by
  obtain ⟨g,_,hg,hc,ht⟩ := hf.offset ha
  rw [through_iff hD hf ha hg hc ht hk, through_iff hE hf ha hg hc ht hk]
  exact hb.alsoInto_iff (h.slot hD hE hf) ((h.taper hD hE hg ha hc).scale _) hu

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Repeating cuts across columns

`Col.functor` sends an object to the column of copies. It scales
ranks and its `repeatCut` operation has the standard coordinate
characterizations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col

open scoped Ac

variable {C : Ac} (c : Col) {X Y : C}

-- Distinct names to avoid collisions with other packing files.

theorem feed_map (f : Mor X Y) (i) :
    (c.pack X).inc i ≫ₐ c.map f = f ≫ₐ (c.pack Y).inc i :=
  Pack.inc_map ..

theorem map_draw (f : Mor X Y) (i) :
    c.map f ≫ₐ (c.pack Y).proj i = (c.pack X).proj i ≫ₐ f :=
  Pack.map_proj ..

@[instance_reducible] def functor : AF C C where
  obj := c.eval
  map := c.map
  map_aid _ := Pack.map_id _
  map_seq _ _ := (Pack.map_seq ..).symm
  map_add f g := (c.pack _).ext_out fun i => by
    rw [Mor.seq_add, feed_map, Mor.add_seq, feed_map, feed_map]

variable [Abel C]

private theorem add_back (V : Sb (c.eval X)) {x}
    (h : ∀ i, (c.pack X).inc i ((c.pack X).proj i x) ∈ V) : x ∈ V := by
  classical
  rw [← Mor.aid_apply x, ← (c.pack X).total, Mor.sum_apply]
  generalize (Finset.univ : Finset c.pos) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact V.add_mem (by rw [Mor.seq_apply]; exact h i) ih

private theorem fieldwise {f : Mor X Y} {x} :
    x ∈ (c.map f).range ↔ ∀ i, (c.pack Y).proj i x ∈ f.range := by
  constructor
  · intro h i
    obtain ⟨y,rfl⟩ := Mor.mem_range.mp h
    rw [← Mor.seq_apply, map_draw, Mor.seq_apply]
    exact Mor.mem_range.mpr ⟨_, rfl⟩
  intro h
  apply c.add_back
  intro i
  obtain ⟨y,e⟩ := Mor.mem_range.mp (h i)
  rw [← e, ← Mor.seq_apply, ← feed_map, Mor.seq_apply]
  exact Mor.mem_range.mpr ⟨_, rfl⟩

theorem functor_exact : (c.functor : AF C C).Exact := by
  apply AF.exact_iff.mpr
  intro X Y Z f g h
  rw [ExactA.iff_range]
  apply le_antisymm
  · rw [Mor.range_le_ker_iff, ← AF.map_seq, Mor.range_le_ker_iff.mp h.range.le, AF.map_zero]
  intro y hy
  change y ∈ (c.map g).ker at hy
  apply (c.fieldwise).mpr
  intro i
  rw [h.range, Mor.mem_ker, ← Mor.seq_apply, ← map_draw, Mor.seq_apply,
    Mor.mem_ker.mp hy, Mor.map_zero]

def repeatCut (u : Sb X) : Sb (c.eval X) := c.functor.sub u

theorem mem_repeatCut {x} {u : Sb X} :
    x ∈ c.repeatCut u ↔ ∀ i, (c.pack X).proj i x ∈ u := by
  change x ∈ (c.map u.incl).range ↔ _
  rw [fieldwise, Sb.range_incl]

theorem mem_num_repeatCut {I : Type} [Fintype I] {u : Sb X} {x} :
    x ∈ (num I).repeatCut u ↔ ∀ i, (copies I X).proj i x ∈ u :=
  (mem_repeatCut _).trans (positions I).forall_congr_right.symm

theorem le_repeatCut {v : Sb (c.eval X)} {u : Sb X} :
    v ≤ c.repeatCut u ↔ ∀ i, ((c.pack X).proj i).push v ≤ u := by
  simp only [Mor.push_le_iff]
  exact ⟨fun h i _ hx => (c.mem_repeatCut.mp (h hx)) i,
    fun h _ hx => (c.mem_repeatCut).mpr fun i => h i hx⟩

theorem repeatCut_le {v : Sb (c.eval X)} {u : Sb X} :
    c.repeatCut u ≤ v ↔ ∀ i, ((c.pack X).inc i).push u ≤ v := by
  simp only [Mor.push_le_iff]
  constructor
  · intro h i x hx
    refine h (c.mem_repeatCut.mpr ?_)
    intro j
    rw [← Mor.seq_apply]
    by_cases h : i = j
    · subst j
      simpa using hx
    rw [Pack.off _ h]
    simp
  intro h x hx
  exact c.add_back _ fun i => h i (c.mem_repeatCut.mp hx i)

theorem functor_scales [Measured C] :
    (c.functor : AF C C).Scales (Fintype.card c.pos : ℝ) := by
  refine ⟨c.functor_exact, fun X => ?_, Nat.cast_nonneg _⟩
  change len C (c.eval X) = _
  rw [(len C).iso ((c.pack X).iso (Pack.biproPack X c.pos) (.refl X)),
    Length.apply_bipro]
  simp

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.Revenue
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Revenue symmetry across a measured span. Uniqueness of Revenue given unilateral sends at matching rates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open scoped Ac

variable {C D H : Ac} [Abel C] [Abel D] [Abel H]
variable {L : AF C H} {R : AF D H}
variable {A : C} {B : D} {i : IsoA (L A) (R B)}
variable {x x' : Sb A} {y y' : Sb B}

namespace Paints

lemma swap (h : Paints L R i x y) : Paints R L i.symm y x := by
  change i.inv.push _ = _
  rw [← h, ← Mor.seq_push, i.hom_inv, Mor.aid_push]

lemma infMe (l : L.Exact) (r : R.Exact) (h : Paints L R i x y)
    (h' : Paints L R i x' y') : Paints L R i (x ⊓ x') (y ⊓ y') := by
  unfold Paints
  rw [l.sub_inf,r.sub_inf,i.hom_isIso.monic.push_inf,h,h']

lemma topMe : Paints L R i ⊤ ⊤ := by
  unfold Paints
  rw [L.sub_top,R.sub_top,Mor.push_top]
  exact i.hom_isIso.epic.range

end Paints

variable [Measured C] [Measured D] [Measured H]
variable (left : L.Scales 1) (right : R.Scales 1)

variable {Z : Type*} [GeneralizedBooleanAlgebra Z]
variable {k : Z → Sb A} {k' : Z → Sb B} {μ ν : Z → ℝ}

section
include left right

lemma Paints.quot (h : Paints L R i x y) : len C x.quot = len D y.quot := by
  apply add_left_cancel (a := (len C).sb x)
  rw [(len C).sb_add_quot, ← left.sb_eq x, ← left.len_eq A,
    ← (len H).sb_push_monic i.hom_isIso.monic, h, right.sb_eq, (len D).sb_add_quot,
    ← right.len_eq]
  exact (len H).iso i

private lemma revenue_left (h : ∀ z, Paints L R i (k z) (k' z))
    (r : Revenue k' μ) : Revenue k μ where
  mass := r.mass
  bound z := ((h z).quot left right).trans_le (r.bound z)
  anti _ _ le := Paints.le_of_le left.faithful_one (h _) (h _) (r.anti le)
  bot := Paints.eq_of_eq left.faithful_one (h _) Paints.topMe r.bot
  sup a b := Paints.eq_of_eq left.faithful_one (h _)
    ((h a).infMe left.exact right.exact (h b)) (r.sup a b)
  attain Ω ε e := by
    simp_rw [fun z => (h z).quot left right]
    exact r.attain _ _ e

theorem revenue_paints (h : ∀ z, Paints L R i (k z) (k' z)) :
    Revenue k μ ↔ Revenue k' μ :=
  ⟨revenue_left right left fun z => (h z).swap, revenue_left left right h⟩

end

theorem revenue_push {V : C} (i : IsoA A V) :
    Revenue k μ ↔ Revenue (fun z => i.hom.push (k z)) μ := by
  refine revenue_paints (AF.scales_id C) (AF.scales_id C) (i := i) ?_
  intro z
  unfold Paints
  rw [AF.id_sub, AF.id_sub]

theorem revenue_eq {u : Z → Sb A} (r : Revenue k μ) (s : Revenue u μ)
    (h : k ≤ u) : k = u := by
  obtain ⟨j,_⟩ := (revenue_iff r.mass).mp r
  obtain ⟨l,m⟩ := (revenue_iff s.mass).mp s
  exact (m.recovery l.mono h j).symm

private lemma revenue_rate_le (r : Revenue k μ) (s : Revenue k ν) (z : Z) : μ z ≤ ν z := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨p,h⟩ := r.attain z ε e
  apply sub_le_iff_le_add.mp
  refine h.trans ?_
  conv_rhs => rw [← s.mass.sum_parts p]
  exact Finset.sum_le_sum fun _ _ => s.bound _

theorem revenue_rate (r : Revenue k μ) (s : Revenue k ν) : μ = ν :=
  funext fun z => le_antisymm (revenue_rate_le r s z) (revenue_rate_le s r z)


lemma sb_vanish (z : len C A = 0) : Subsingleton (Sb A) := by
  have e : (⊤ : Sb A) = ⊥ := by
    rw [← (len_faithful C).sb_eq_zero, Length.sb_top, z]
  exact ⟨fun _ _ => le_antisymm (le_top.trans (e.le.trans bot_le))
    (le_top.trans (e.le.trans bot_le))⟩

theorem revenue_vanish (z : len C A = 0) : Revenue k (fun _ => 0) := by
  have := sb_vanish z
  refine ⟨⟨fun {_ _} _ => (Subsingleton.elim _ _).le, ⟨rfl,by simp⟩, ?_⟩,
    ⟨Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩, ?_⟩
  · intro a
    rw [← z, ← (len C).sb_add_quot (k a)]
    exact le_add_of_nonneg_left ((len C).nonneg _)
  · intro a ε h
    classical
    refine ⟨⊤, (sub_nonpos.mpr h.le).trans ?_⟩
    exact Finset.sum_nonneg fun _ _ => (len C).nonneg _

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

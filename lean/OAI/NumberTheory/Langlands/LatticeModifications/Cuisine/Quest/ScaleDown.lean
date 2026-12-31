module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower

/-!
# Almost exactness pulled back along small quotients

We use a basic gap estimate for subobjects of X pushed along an epi X → Y.
Costs only the length drop. For a cubical defect, the supply (boundaries) maps
onto downstairs supply, demand (cycles) may map to less than downstairs demand;
so the estimate pulls *back*. In particular, gaplessness upstairs follows from
a system of gapless quotients with arbitrarily small length drop.

This is a raw-complex argument; no commutation around faces needed. Applied
to payment cubes: vertical arrows come from maps of assemblies, when moving to
larger kernels. Length drop is just the change in fees × mass.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.ScaleDown

section

open scoped Ac
variable {C : Ac} [Abel C] [Measured C] {X Y : C} {p : Mor X Y}

lemma len_push_le (S : Sb X) : rk (p.push S) ≤ rk S := by
  rw [Sb.rk_eq, Sb.rk_eq, ← (len C).sb_push_add p S]
  exact le_add_of_nonneg_right ((len C).sb_nonneg _)

lemma len_forward (ep : p.Epic) (S : Sb X) :
    rk S ≤ rk (p.push S) + (len C X - len C Y) := by
  rw [Sb.rk_eq, Sb.rk_eq, ← (len C).sb_push_add p S]
  apply add_le_add le_rfl
  rw [← (len C).rk_epic ep, ← (len C).ker_add_rk p, add_sub_cancel_right]
  exact (len C).sb_mono inf_le_right

lemma gap_forward (ep : p.Epic) (S T : Sb X) :
    gap S T ≤ gap (p.push S) (p.push T) + (len C X - len C Y) := by
  rw [gap_eq, gap_eq, ← Mor.push_sup, sub_add_eq_add_sub]
  exact sub_le_sub (len_forward ep _) (len_push_le _)

lemma len_shift (ep : p.Epic) {S : Sb X} {T : Sb Y} (h : p.push S = T) :
    |(len _).sb S - (len _).sb T| ≤ len C X - len C Y := by
  subst T
  rw [← Sb.rk_eq, ← Sb.rk_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr (len_push_le (p := p) S)), sub_le_iff_le_add']
  exact len_forward ep _

lemma defect_eq (S T : Sb X) : len C (S.defect T) = gap S T := by
  rw [Sb.gap_eq_rk, Length.rk_incl_seq]
  rfl

lemma defect_shift (ep : p.Epic) {S T : Sb X} {S' T' : Sb Y}
    (h : p.push S = S') (k : p.push T = T') :
    |len C (S.defect T) - len C (S'.defect T')| ≤ len C X - len C Y := by
  subst S' T'
  rw [defect_eq, defect_eq, abs_of_nonneg (sub_nonneg.mpr (p.gap_push S T)), sub_le_iff_le_add']
  exact gap_forward ep _ _

end

open Cube Filter
open scoped Ac Topology

section

variable {C : Ac} [Abel C] [Measured C] {n : ℕ} {X : Vtx n → C}
    {e : ∀ s t, Edge s t → Mor (X s) (X t)}

/-- Raw Koszul deficit on an image-precise quotient controls the original
deficit; the entire loss comes from vertex kernels. -/
lemma cube {Y : Vtx n → C} {f : ∀ s t, Edge s t → Mor (Y s) (Y t)}
    {S : ∀ v, Sb (X v)} {T : ∀ v, Sb (Y v)}
    (p : ∀ s, Mor (X s) (Y s)) (epi : ∀ s, (p s).Epic)
    (comm : ∀ s t g, e s t g ≫ₐ p t = p s ≫ₐ f s t g)
    (push : ∀ v, (p v).push (S v) = T v)
    (k : ℕ) :
    len C (Cube.gap X e S (fun _ => ⊥) k) ≤
      len C (Cube.gap Y f T (fun _ => ⊥) k) + ∑ v, (len C (X v) - len C (Y v)) := by
  let j k := bipro.map (fun v : Layer n k => p v)
  have epi' k : (j k).Epic := (bipro.epic_map_iff _).mpr fun _ => epi _
  have d k : diff X e k ≫ₐ j (k+1) = j k ≫ₐ diff Y f k := by
    -- as in Round.clear_equiv
    apply bipro.ext
    intro t s
    rw [bipro.entry_seq_map, bipro.entry_map_seq, entry_diff, entry_diff]
    unfold inc
    split
    · change (p t).postHom (_ • _) = (p s).preHom (_ • _)
      rw [map_zsmul, map_zsmul]
      exact congrArg (_ • ·) (comm ..)
    · simp
  have push' k : (j k).push (layerCut X S k) = layerCut Y T k := by
    simp only [layerCut, j, bipro.push_prodPi, push]

  have supply' k : (j k).push (supply X e S (fun _ => ⊥) k) = supply Y f T (fun _ => ⊥) k := by
    cases k with
    | zero => simp [supply, layerCut]
    | succ k =>
      rw [supply, supply, Mor.push_sup, ← Mor.seq_push, d k, Mor.seq_push, push']
      simp [layerCut]

  rw [Cube.gap, Cube.gap, defect_eq, defect_eq]
  apply (gap_forward (epi' _) _ _).trans
  rw [supply']
  apply add_le_add (gap_mono_left ?_ _)
  · rw [Length.apply_bipro, Length.apply_bipro, ← Finset.sum_sub_distrib]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun v : Vtx n => level v = k)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      sub_nonneg.mpr ((len C).epic_le (epi _)))
  · refine le_inf (((j k).push_mono inf_le_left).trans (push' k).le) ?_
    rw [← Mor.push_le_iff, ← Mor.seq_push, ← d k, Mor.seq_push]
    apply ((j (k+1)).push_mono (Mor.push_le_iff.mpr inf_le_right)).trans
    simp [layerCut]

lemma noGap_of_limit {J : Type} {l : Filter J} [l.NeBot]
    (Y : J → Vtx n → C) (f : ∀ j s t, Edge s t → Mor (Y j s) (Y j t))
    (t : ∀ v, Tendsto (fun j => len C (Y j v)) l (𝓝 (len C (X v))))
    (h : ∀ᶠ j in l, NoGap (Y j) (f j) ∧ ∃ p : ∀ s, Mor (X s) (Y j s),
      (∀ s, (p s).Epic) ∧ ∀ s t g, e s t g ≫ₐ p t = p s ≫ₐ f j s t g) :
    NoGap X e := by
  intro k
  have u : Tendsto (fun j => ∑ v, (len C (X v) - len C (Y j v))) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (v : Vtx n) _ =>
      (t v).const_sub (len C (X v)))
  refine gap_nonpos.mp (ge_of_tendsto u ?_)
  filter_upwards [h] with j hj
  obtain ⟨exact', p, epi, comm⟩ := hj
  have push (v) : (p v).push ⊤ = ⊤ := by rw [Mor.push_top, (epi v).range]
  simpa [Cube.gap, defect_eq, gap_eq_zero.mpr (exact' k)] using cube p epi comm push k

end

/-! ## Comparing assembled payments -/

open PIT Supply
open scoped Wage
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {Z : Type} [GeneralizedBooleanAlgebra Z] {p : Lamps M}

section

variable {U : UFrame I} [U.CI]
    {r q : Recipe U p Z} {x : Qty} {A : Batch M.N} {μ ν : Z → ℝ}

def dropMap (r q : Recipe U p Z) (z : Z) (x : Qty) (A : Batch M.N) :=
  act (r.total z x A).β (q.total z x A).β (aid _)

/-- Comparing earnings at a vertex. -/
structure Row (r q : Recipe U p Z) (μ ν : Z → ℝ) (x : Qty) (A : Batch M.N) : Prop where
  left (z) : Assembly z (r.k x A) μ (r.total z x A).β
  right (z) : Assembly z (q.k x A) ν (q.total z x A).β
  le (z) : r.k x A z ≤ q.k x A z

variable (h : Row r q μ ν x A) (z : Z)
include h

omit [U.CI] in
private lemma Row.send : (aid _).push (r.k x A z) ≤ q.k x A z := by simpa using h.le z

lemma Row.epi : (dropMap r q z x A).Epic :=
  (h.left z).epic (h.right z) h.send (IsoA.refl _).hom_epic

omit [U.CI] in
lemma Row.loss :
    len _ (r.total z x A).obj - len _ (q.total z x A).obj = μ z - ν z :=
  congrArg₂ _ (h.left z).attains (h.right z).attains

lemma Row.drop_beta (i) :
    (r.total z x A).β i ≫ₐ dropMap r q z x A = (q.total z x A).β i := by
  rw [dropMap, (h.left z).comm (h.right z) h.send, Mor.aid_seq]

lemma Row.comm {y B μ' ν'} (j : Row r q μ' ν' y B)
    (d : Mor (meal U p A) (meal U p B))
    (hr : ∀ z, d.push (r.k x A z) ≤ r.k y B z)
    (hq : ∀ z, d.push (q.k x A z) ≤ q.k y B z) :
    act (r.total z x A).β (r.total z y B).β d ≫ₐ dropMap r q z y B =
      dropMap r q z x A ≫ₐ act (q.total z x A).β (q.total z y B).β d := by
  rw [dropMap, dropMap,
    ← (h.left z).act_seq (j.left z) (j.right z) hr j.send,
    ← (h.left z).act_seq (h.right z) (j.right z) h.send hq]
  simp

end


lemma earns_test {s : Station I} [s.U.CI] {r : Recipe s.U p Z} {wide fee}
    (g : r.Good s wide fee)
    {x} (hw : wide x) {A d m c} (sw : Swell M s x A d m c) (z : Z) :
    Assembly z (r.k x A) (fun i => c * fee x i) (r.total z x A).β :=
  collect_spec (((g.earns hw sw).captures z).exists_assembly (s.U.ranked_climb _) (fun _ => trivial))

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.ScaleDown

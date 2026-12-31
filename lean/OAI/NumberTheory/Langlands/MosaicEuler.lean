module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Euler
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicLevels

/-!
# Euler products for mosaics

An identity: the Euler class of the chain is that of the flags squared,
up to sign. Here we prove the weight identity for split flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {K : Type*} [CommRing K]

namespace FlagShape.Level

variable {m : ℕ} {w : Fin m → ℕ} {J : Type} [Fintype J]

/-- Euler factor of the tangent space to flags. -/
def euler (l : Level w J) (z : J → K) : K :=
  ∏ i, ∏ j, if l.level i < l.level j then z i - z j else 1

variable (l : Level w J)

lemma euler_ne [IsDomain K] {z : J → K} (h : Function.Injective z) :
    l.euler z ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · rename_i hij
    exact sub_ne_zero.mpr fun e => hij.ne (congrArg _ (h e))
  · exact one_ne_zero

lemma euler_neg (z : J → K) :
    l.euler (-z) = (-1) ^ dim w * l.euler z := by
  rw [← l.card_pairs, Fintype.card_subtype, ← Finset.prod_const, Finset.prod_filter,
    Fintype.prod_prod_type, euler, euler, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases e : l.level i < l.level j <;> simp [e, sub_eq_add_neg, add_comm]

lemma euler_square (z : J → K) :
    (-1) ^ dim w * l.euler z ^ 2 =
      ∏ i, ∏ j, if l.level i = l.level j then 1 else z i - z j := by
  rw [sq, ← mul_assoc, ← euler_neg, euler, euler, Finset.prod_comm,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy (l.level i) (l.level j) with e|e|e
  · simp [e, e.ne, e.not_gt]
  · simp [e]
  · simp [e, e.ne', e.not_gt, sub_eq_add_neg, add_comm]

end FlagShape.Level

namespace LatticeModifications

open FlagShape

variable {n : ℕ} {E : Type} {w : List (Step n E)}

lemma Fix.prod_eg_level {m : ℕ} {v : Fin m → ℕ} (z : Fin n → K) (l : Level v (Fin n)) :
    ∏ e, Fix.eg z (Finset.univ.filter (fun i => l.level i = e)) =
      (-1) ^ dim v * l.euler z ^ 2 := by
  simp only [Fix.eg, Finset.prod_filter]
  rw [Finset.prod_comm, Level.euler_square]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _),
    show (Finset.univ.filter (fun j => l.level j = l.level i))ᶜ =
      Finset.univ.filter (fun j => l.level i ≠ l.level j) by ext; simp [eq_comm],
    Finset.prod_filter]
  simp

namespace Mosaic

variable (a : Mosaic w)

/-- Euler factor for flags at simultaneous split flags. -/
def euler (z : E → Fin n → K) (l : a.Levels) : K :=
  ∏ b : a.Block, (l b).euler (z b.val.factor)

lemma euler_ne [IsDomain K] {z : E → Fin n → K} (hz : ∀ e, Function.Injective (z e))
    (l : a.Levels) : a.euler z l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Level.euler_ne _ (hz _)

variable (z : E → Fin n → K)

private lemma forward_factor (b : Polygon w) (i : b.Edge) (I : (w.get (b.edge i)).Idx) :
    Fix.factor z (w.get (b.edge i)) I =
      (if b.forward then 1 else (-1) ^ (w.get (b.edge i)).dim) *
      Fix.factor z (b.step i) ⟨I.val, I.2.trans (b.step_rank i).symm⟩ := by
  simp only [Fix.factor, b.step_factor, Step.dim, b.step_rank]
  simp only [Polygon.step]
  by_cases h : b.forward <;> by_cases d : (w.get (b.edge i)).down <;>
    simp [-List.get_eq_getElem, h, d, ← mul_assoc, ← mul_pow]

private lemma oriented_factor (b : Polygon w) (i : b.Edge) (hi : b.Active i)
    (l : Level b.wt (Fin n)) (I : (b.step i).Idx) (h : I.val = b.selected l i) :
    Fix.factor z (b.step i) I =
      Fix.eg (z b.factor) (Finset.univ.filter (fun j => l.level j = i)) := by
  unfold Polygon.Active at hi
  by_cases d : (b.step i).down
  · rw [Fix.factor_down _ _ _ d, h, hi, Polygon.selected]
    simp [d]
  · rw [Fix.factor_up_compl _ _ _ d, h, hi, Polygon.selected]
    simp [d]

private lemma prod_block (l : a.Levels) (b : a.Block) [DecidablePred b.val.Active] :
    (∏ i : {i // b.val.Active i},
      Fix.factor z (w.get (b.val.edge i)) (a.idxs l (b.val.edge i))) =
      (-1) ^ FlagShape.dim b.val.wt * (l b).euler (z b.val.factor) ^ 2 := by
  let f (i : b.val.Edge) :=
    (if b.val.forward then 1 else (-1 : K) ^ (b.val.wt i * (n - b.val.wt i))) *
    Fix.eg (z b.val.factor) (Finset.univ.filter fun j => (l b).level j = i)
  trans ∏ i, f i
  · rw [← Fintype.prod_subtype_mul_prod_subtype (p := b.val.Active) f]
    refine (mul_one _).symm.trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl (fun i _ => ?_)) (Finset.prod_eq_one (fun i _ => ?_)).symm)
    · rw [forward_factor, oriented_factor _ _ _ i.property (l b) _
          (a.idxs_edge _ _ _ i.property), ← b.val.dim_piece i.property]
    · have h (j) : (l b).level j ≠ i.val :=
        fun e => i.2 (e ▸ b.val.active_level (l b) j)
      simp [f, h, Fix.eg, b.val.wt_other i.2]
  · have he := FlagShape.dim_twice b.val.wt
    rw [a.total _ b.property] at he
    unfold f
    rw [Finset.prod_mul_distrib, Fix.prod_eg_level]
    cases b.val.forward
    · simp [Finset.prod_pow_eq_pow_sum, ← he, pow_mul _ 2]
    · simp

lemma total_idxs (l : a.Levels) :
    Fix.total z (a.idxs l) = (-1) ^ a.dim * a.euler z l ^ 2 := by
  classical
  rw [Fix.total, ← a.activeEquiv.prod_comp, Fintype.prod_sigma, dim, euler,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ => prod_block a z l b

end Mosaic
end LatticeModifications

end OAI.NumberTheory.Langlands

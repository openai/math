module
public import OAI.NumberTheory.RankCircuits.LT.Base.Product
import Mathlib.Algebra.Module.ZLattice.Summable

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


structure Fence where
  rail : Nat.Primes → ℝ
  nonneg (p : Nat.Primes) : 0 ≤ rail p
  late : ∀ᶠ p in cofinite, rail p = 1

namespace Fence

def pen (b : Fence) (x : Ade L) : Prop := ∀ p, ‖x (some p)‖ ≤ b.rail p

variable (a b : Fence)

def join : Fence :=
  ⟨fun p => max (a.rail p) (b.rail p), fun p => (a.nonneg p).trans (le_max_left ..),
    (a.late.and b.late).mono fun _ h => by rw [h.1,h.2,max_self]⟩

def prod : Fence :=
  ⟨fun p => a.rail p * b.rail p, fun p => mul_nonneg (a.nonneg p) (b.nonneg p),
    (a.late.and b.late).mono fun _ h => by rw [h.1,h.2,mul_one]⟩

lemma pen_sub {x y : Ade L} (hx : a.pen x) (hy : b.pen y) : (a.join b).pen (x-y) := by
  intro p
  rw [Ade.sub_apply,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (hx p) ((norm_neg _).trans_le (hy p)))

lemma pen_mul {x y : Ade L} (hx : a.pen x) (hy : b.pen y) : (a.prod b).pen (x*y) := by
  intro p
  rw [Ade.mul_apply]
  exact (norm_mul_le ..).trans (mul_le_mul (hx p) (hy p) (norm_nonneg _) (a.nonneg p))

lemma find_rail (P : Nat.Primes → ℝ → Prop)
    (late : ∀ᶠ p in cofinite, P p 1) (exists_ : ∀ p, ∃ r, 0 ≤ r ∧ P p r) :
    ∃ b : Fence, ∀ p, P p (b.rail p) := by
  have h p : ∃ r, 0 ≤ r ∧ P p r ∧ (P p 1 → r = 1) := by
    by_cases e : P p 1
    · exact ⟨1,zero_le_one,e,fun _ => rfl⟩
    obtain ⟨r,i,k⟩ := exists_ p
    exact ⟨r,i,k,fun hr => (e hr).elim⟩
  choose r i k l using h
  exact ⟨⟨r,i,late.mono l⟩,k⟩

lemma of_compact {s : Set (Ade L)} (hs : IsCompact s) :
    ∃ b : Fence, ∀ x ∈ s, b.pen x := by
  obtain ⟨b,h⟩ := find_rail (fun p r => ∀ x ∈ s, ‖x (some p)‖ ≤ r)
    ((cofinite_row.mp (Ade.rip.compact_late hs)).mono fun p h x hx => B.mem_int.mp (h x hx))
    (fun p => by
      obtain ⟨r,h⟩ := hs.exists_bound_of_continuousOn (Ade.continuous_ap (some p)).continuousOn
      exact ⟨max r 0,le_max_right ..,fun x hx => (h x hx).trans (le_max_left ..)⟩)
  exact ⟨b,fun x hx p => h p x hx⟩

private lemma weight_aux {A E : Type} [AddCommGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : AddSubgroup A) (p : A →+ E) (hp : Function.Injective p)
    (fin : ∀ R, {x | x ∈ G ∧ ‖p x‖ ≤ R}.Finite) (n : ℕ) :
    ∃ N, n ≤ N ∧ Summable ((G : Set A).indicator (fun x => ‖p x‖⁻¹ ^ N)) := by
  let Λ := (G.map p).toIntSubmodule
  have small (R : ℝ) : {x : Λ | ‖x‖ ≤ R}.Finite := by
    apply (((fin R).image p).preimage Subtype.val_injective.injOn).subset
    intro x hx
    obtain ⟨y,hy,e⟩ := x.property
    exact ⟨y,⟨hy,by rw [e]; exact hx⟩,e⟩
  have : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain rfl : x = y := (Set.mem_singleton_iff.mp hy).symm
    have u : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖+1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [u, ((small (‖x‖+1)).sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds
      (x:=x) (fun h => h.2 rfl)] with y hy h using by_contra fun ne => h ⟨hy.le,ne⟩
  obtain ⟨N,hN⟩ := exists_gt (max (Module.finrank ℤ Λ) n)
  refine ⟨N,(le_max_right ..).trans hN.le,summable_subtype_iff_indicator.mp ?_⟩
  let f : G → Λ := fun x => ⟨p x.val,x.val,x.property,rfl⟩
  have h := (ZLattice.summable_norm_pow_inv Λ N ((le_max_left ..).trans_lt hN)).comp_injective
    (show Function.Injective f from fun _ _ e =>
      Subtype.ext (hp (congrArg Subtype.val e)))
  refine h.congr fun x => ?_
  dsimp only [Function.comp]
  rw [show ‖f x‖ = ‖p x.val‖ by rfl]

lemma weight (n : ℕ) :
    ∃ N, n ≤ N ∧ Summable ({x : L | b.pen (Ade.diag x)}.indicator
      (fun x => ‖B.diag none x‖⁻¹ ^ N)) := by
  let G : AddSubgroup L :=
    { carrier := {x | b.pen (Ade.diag x)}
      zero_mem' := by
        intro p
        rw [map_zero,Ade.zero_apply,norm_zero]
        exact b.nonneg p
      add_mem' := by
        intro x y hx hy p
        rw [map_add,Ade.add_apply]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx p) (hy p))
      neg_mem' := by
        intro x hx p
        rw [map_neg,Ade.neg_apply,norm_neg]
        exact hx p }
  refine weight_aux G (B.diag none).toAddMonoidHom (B.diag (K:=L) none).injective ?_ n
  intro R
  let r (u : Row) := u.elim R b.rail
  refine (Ade.finite_diag (K:=L) (Ade.compact_box
      (fun u => Metric.closedBall 0 (r u)) (fun _ => isCompact_closedBall ..)
      (cofinite_row.mpr (b.late.mono fun p e x hx => B.mem_int.mpr (by simpa [r,e] using hx))))).subset ?_
  rintro y ⟨hy,h⟩ u
  rw [Metric.mem_closedBall,dist_zero_right]
  cases u with
  | none => rw [Ade.diag_apply]; exact h
  | some p => exact hy p

end Fence
end Theta
end OAI.NumberTheory.RankCircuits.LT

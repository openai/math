module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filtered
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Slopes
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.GaugeNear

/-!
# Matrix Lang equation

Use depths collecting weight at roots of cycles. Domain entries have
variable depths `d`, target entries have depths `t`, both in [-D,D].
We apply the graded lifting method to 1 - U T, for any left factor U
sufficiently close to 1.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} [Fintype E]
    {σ : Equiv.Perm E} {M : Model n E} {D : ℤ}
    {k : Type} [Field k] [CharP k p] [IsAlgClosed k]

variable (σ M D) in
structure Plan where
  d : Entries n E → ℤ
  good : (hom σ M M).Collected d
  lower a : -D ≤ (hom σ M M).target d a
  upper a : d a ≤ D
  nonneg : 0 ≤ D

namespace Plan

variable (σ M) in
lemma exists_plan : ∃ D, Nonempty (Plan σ M D) := by
  obtain ⟨d,h⟩ := (hom σ M M).exists_collected
  obtain ⟨u,hu⟩ := (Set.finite_range d).bddAbove
  obtain ⟨l,hl⟩ := (Set.finite_range ((hom σ M M).target d)).bddBelow
  exact ⟨max 0 (max u (-l)), ⟨d,h,
    fun a => le_trans (by omega) (hl (Set.mem_range_self a)),
    fun a => le_trans (hu (Set.mem_range_self a)) (by omega), le_max_left ..⟩⟩

variable (P : Plan σ M D)

abbrev t := (hom σ M M).target P.d

lemma t_le a : P.t a ≤ P.d a := (hom σ M M).target_le P.d _

variable {X U : MatFamily n E (Laurent p k)} {l m : ℤ}

lemma fil_of_t (h : Depth P.t l (entries X)) : X.Fil (-D + l) :=
  fun e i j => (h (e,i,j)).weaken (by gcongr; exact P.lower _)

lemma depth_d (h : X.Fil m) (hm : D + l ≤ m) : Depth P.d l (entries X) :=
  fun _ => (h _ _ _).weaken ((add_le_add_left (P.upper _) _).trans hm)

lemma t_of_d (h : Depth P.d l (entries X)) : Depth P.t l (entries X) :=
  fun a => (h a).weaken (by gcongr; exact P.t_le _)

local notation "T₀" => T σ (eval p k M) (eval p k M)
local notation "W" => hom σ M M

private lemma exact_T (hx : Depth P.d l (entries X)) (a : Entries n E) :
    (entries (T₀ X) a).Fil ((W).weight a + P.d ((W).perm a) + l) := by
  rw [T_eval, add_assoc]
  exact (Laurent.pz_fil _).mul ((Laurent.fil_frob).mpr (hx _))

lemma depth_T (hx : Depth P.d l (entries X)) : Depth P.t l (entries (T₀ X)) :=
  fun a => (P.exact_T hx a).weaken (by gcongr; exact min_le_right ..)

private lemma row_diff (hx : Depth P.d l (entries X)) :
    row P.t l (entries (X - T₀ X)) = (W).residue P.d p (row P.d l (entries X)) := by
  funext a
  rw [map_sub]
  simp only [row, Pi.sub_apply, Weighted.residue]
  rw [(P.t_of_d hx a).digit_sub (P.depth_T hx a)]
  congr 1
  · split
    · rename_i e; unfold t; rw [e]
    · exact hx a _ (by gcongr; exact lt_of_le_of_ne (P.t_le a) ‹_›)
  · split
    · rename_i e
      rw [T_eval]
      change (Laurent.pz _ _ _ * _).digit _ = _
      rw [Laurent.digit_pz_mul, Laurent.digit_frob]
      unfold t
      rw [e, add_assoc, add_sub_cancel_left]
    · exact P.exact_T hx a _ (by gcongr; exact lt_of_le_of_ne (min_le_right ..) ‹_›)

variable (σ M U) in
@[expose] def lang :
    (Entries n E → Laurent p k) →+ (Entries n E → Laurent p k) where
  toFun x := entries (entries.symm x - U * T₀ (entries.symm x))
  map_zero' := by simp
  map_add' _ _ := by rw [map_add,map_add,mul_add,add_sub_add_comm,map_add]

omit [Fintype E] in
lemma lang_entries (X : MatFamily n E (Laurent p k)) :
    lang σ M U (entries X) = entries (X - U * T₀ X) := rfl

private lemma error (hu : (U-1).Fil (D+D+1)) (hx : Depth P.d l (entries X)) :
    Depth P.t (l+1) (lang σ M U (entries X) - entries (X - T₀ X)) := by
  have hf := hu.mul (P.fil_of_t (P.depth_T hx))
  have e : X - U * T₀ X - (X - T₀ X) = -((U-1)*T₀ X) := by
    rw [sub_mul, one_mul]; abel
  rw [lang_entries, ← map_sub, e]
  exact P.t_of_d (P.depth_d hf.neg (by omega))

lemma graded (hu : (U-1).Fil (D+D+1)) :
    Graded (lang σ M U) P.d P.t ((W).residue P.d p) where
  map := by
    intro l x hx
    obtain ⟨X,rfl⟩ := entries.surjective x
    have h : Depth P.t l (entries (X - T₀ X)) := by
      rw [map_sub]
      exact (P.t_of_d hx).sub (P.depth_T hx)
    simpa using ((depth_succ.mp (P.error hu hx)).1.add h)
  row_map := by
    intro l x hx
    obtain ⟨X,rfl⟩ := entries.surjective x
    rw [← P.row_diff hx]
    funext a
    exact Laurent.fil_sub_iff.mp (P.error hu hx a) _ (by omega)
  fiber _ := (W).residue_fiber P.d p P.good _

lemma solve (hu : (U-1).Fil (D+D+1))
    {Y : MatFamily n E (Laurent p k)} (hy : Depth P.t l (entries Y)) :
    ∃ X, Depth P.d l (entries X) ∧ X - U * T₀ X = Y := by
  obtain ⟨x,hx,e⟩ := (P.graded hu).solve hy
  obtain ⟨X,rfl⟩ := entries.surjective x
  exact ⟨X,hx,entries.injective e⟩

open Gauge

include P

lemma correct {A : Gauge n E (Laurent p k)} (ha : A.Near l) (hl : 2*D < l) :
    ∃ H : Gauge n E (Laurent p k),
      H.Near (l-2*D) ∧ Normal σ (A * eval p k M) H M := by
  obtain ⟨X,hx,e⟩ := P.solve (ha.weaken (by omega))
    (P.t_of_d (P.depth_d (l := l-D) ha (by omega)))
  have h : (X+1-1).Fil (l-2*D) := by
    rw [add_sub_cancel_right]
    exact (P.fil_of_t (P.t_of_d hx)).weaken (by omega)
  obtain ⟨H,hH,_⟩ := Gauge.of_near (h.weaken (by omega))
  refine ⟨H, by rwa [Near,hH], ?_⟩
  have t : T₀ 1 = 1 := by
    rw [← map_one matrix, T_matrix, map_one, mul_one, mul_inv_cancel]
  have eq : A * (eval p k M * F σ H * (eval p k M)⁻¹) = H := by
    apply matrix_injective
    rw [map_mul, ← T_matrix,hH,map_add,t,mul_add,mul_one]
    -- X - A * T X = A - 1
    rw [sub_eq_sub_iff_add_eq_add] at e
    exact (e.trans (add_comm ..)).symm
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc] at eq
  exact eq

variable {C H : Gauge n E (Laurent p k)} {B : ℤ}

/-- Correct an approximate normalization. -/
lemma correct_normal (hb : H.Bounded B)
    (ha : (H⁻¹ * (C * F σ H) * (eval p k M)⁻¹).Near l) (hl : 2*D < l) :
    ∃ K, Normal σ C K M ∧ K.Bounded B := by
  obtain ⟨J,hj,e⟩ := P.correct ha hl
  refine ⟨H*J, ?_, by simpa using hb.mul (hj.bounded (by omega))⟩
  unfold Normal at *
  rw [inv_mul_cancel_right, mul_assoc, inv_mul_eq_iff_eq_mul, mul_assoc] at e
  rw [map_mul,mul_assoc]
  exact e

lemma approx (hb : H.Bounded B)
    (ha : (matrix (C * F σ H * (eval p k M)⁻¹) - matrix H).Fil (2*D+B+1)) :
    ∃ K, Normal σ C K M ∧ K.Bounded B := by
  have g := hb.2.mul ha
  rw [mul_sub, matrix_inv_mul_matrix, ← map_mul, ← mul_assoc] at g
  exact P.correct_normal hb g (by omega)

lemma perturb (hn : Normal σ C H M) (hb : H.Bounded B)
    {A : Gauge n E (Laurent p k)} (ha : A.Near l) (hl : 2*D+2*B < l) :
    ∃ K, Normal σ (A*C) K M ∧ K.Bounded B := by
  apply P.correct_normal (l := l-2*B) hb _ (by omega)
  unfold Normal at hn
  rw [mul_assoc A, hn, ← mul_assoc A, ← mul_assoc, mul_inv_cancel_right, ← mul_assoc]
  exact ha.conj hb

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Plan

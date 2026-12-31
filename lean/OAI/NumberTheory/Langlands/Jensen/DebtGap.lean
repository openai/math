module

public import OAI.NumberTheory.Langlands.Jensen.DebtBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.BLine.ApproxTest
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric

/-! # Limits of debt motions pass calls -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jensen

open Filter BLine Rack
open scoped Topology

universe u v
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {J : Type*} {F : Filter J} {U : Set (BLine K)}

theorem Spry.bounded {x : J → K → ℝ} (hx : Spry F U x) {f : K → ℝ}
    (ht : ∀ z, pt z ∈ U → Tendsto (fun j => x j z) F (𝓝 (f z)))
    (hc : IsCompact U) : ∃ M : ℝ, ∀ᶠ j in F, ∀ z, pt z ∈ U → |x j z| ≤ M := by
  apply hc.induction_on (p := fun S => ∃ M : ℝ, ∀ᶠ j in F, ∀ z, pt z ∈ S → |x j z| ≤ M)
  · exact ⟨0, by simp⟩
  · rintro _ _ h ⟨M,k⟩
    exact ⟨M,k.mono fun _ k z hz => k z (h hz)⟩
  · rintro _ _ ⟨m,h⟩ ⟨n,k⟩
    exact ⟨max m n,(h.and k).mono fun _ ⟨h,k⟩ z hz =>
      hz.elim (fun e => le_max_of_le_left (h z e)) (fun e => le_max_of_le_right (k z e))⟩
  intro p hp
  obtain ⟨V,hV,m,h⟩ := hx.bound p hp
  refine ⟨_, inter_mem_nhdsWithin _ hV, ?_⟩
  by_cases e : ∃ z, pt z ∈ V ∩ U
  · obtain ⟨z,hz⟩ := e
    refine ⟨m + (|f z| + 1), ?_⟩
    have hj : ∀ᶠ j in F, |x j z| < |f z| + 1 := (ht z hz.2).abs (gt_mem_nhds (by linarith))
    filter_upwards [h,hj] with j h hj y hy
    simpa using (dist_triangle (x j y) (x j z) 0).trans
      (add_le_add (h z hz.1 y hy.2) (by simpa using hj.le : dist _ _ ≤ |f z| + 1))
  · exact ⟨0,.of_forall fun _ y hy => (e ⟨y,hy.2,hy.1⟩).elim⟩

theorem Spry.nonneg_mul {x : J → K → ℝ} (hx : Spry F U x) {r : ℝ} (hr : 0 ≤ r) :
    Spry F U (fun j z => r * x j z) := by
  rcases hr.eq_or_lt with rfl|hr
  · simpa using (Spry.const (fun _ => (0 : ℝ)) (U := U) (F := F))
  constructor
  · intro p hp
    obtain ⟨s,hs,m,h⟩ := hx.bound p hp
    exact ⟨s,hs,r*m,h.mono fun _ h z hz y hy => by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (h z hz y hy) hr.le⟩
  · intro z hz ε hε
    exact (hx.equi z hz (ε/r) (by positivity)).mono fun _ k => k.mono fun _ k =>
      k.mono fun _ k => by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr, ← Real.dist_eq]
        exact (le_div_iff₀' hr).mp k

variable [IsAlgClosed K]

private theorem pass [CompleteSpace K] [F.NeBot] (ho : IsOpen U) (f : K → ℝ)
    (h : ∀ ε > 0, ∃ x : J → K → ℝ,
      (∀ᶠ j in F, ApproxTestOn U (x j) ε) ∧ Spry F U x ∧
      ∀ z, pt z ∈ U → Tendsto (fun j => x j z) F (𝓝 (f z))) :
    WPSHOn U f := by
  intro p hp
  obtain ⟨b,hb,hU⟩ := exists_box (ho.mem_nhds hp)
  have hV := interior_subset.trans hU
  refine wpshOn_of_approxTest (F := F) isOpen_interior ?_ p hb
  intro ε hε
  obtain ⟨x,hx,s,t⟩ := h ε hε
  refine ⟨x,hx.mono fun _ h => ⟨fun _ k => h.bounded (k.trans hV),
    fun _ k => h.test (k.trans hV)⟩,fun z hz => t z (hV hz),?_,?_⟩
  · obtain ⟨M,hM⟩ := (s.mono hU).bounded (fun z hz => t z (hU hz)) b.isCompact
    exact ⟨M,hM.mono fun _ k z hz => k z (interior_subset hz)⟩
  · intro z hz c hc
    obtain ⟨d,hd,hd'⟩ := exists_between hc
    have e : ∀ᶠ j in F, x j z < d := t z (hV hz) (gt_mem_nhds hd)
    exact (s.equi z (hV hz) (c-d) (by linarith)).mono fun _ k => (k.and e).mono
      fun _ ⟨k,e⟩ => k.mono fun _ a => by
        rw [Real.dist_eq, abs_le] at a
        linarith

private theorem gap_le {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A} (x y : S A) :
    gap x y ≤ dist x y := by simpa [LMS.mass] using BTMetric.gap_le_dist x y

variable [CompleteSpace K] [DebtAPI.{u,v}]

theorem debtApproximation (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} [S.Pure]
      {g} (_ : On S U g) {A} {x : K → S A} {a} (_ : DebtOn S U g x a D) {b} (_ : HarmOn U b) (y : S A),
      ApproxTestOn U (fun z => gap y (x z) + c*(a z - b z)) ε := by
  obtain ⟨c,c0,hc⟩ := DebtAPI.result.{u,v} hε D
  refine ⟨c,c0,?_⟩
  intro C _ _ S _ g hg A x a hx b hb y
  constructor
  · intro B hB
    cases isEmpty_or_nonempty B.Sample
    · exact HasBound.of_abs_le (C := 0) (fun z => isEmptyElim z)
    rename_i nz
    obtain ⟨z⟩ := nz
    obtain ⟨T,-⟩ := Box.exists_test z
    obtain ⟨p,q,-⟩ := hc (hg.joint hB T) (hx hB T)
    have t := T.bounded (T.harm_mem (hb.mono hB))
    obtain ⟨M,hM⟩ := p.dist_le y
    refine (HasBound.of_abs_le (C := M) ?_).add ((q.sub t).const_mul c)
    intro z
    rw [abs_of_nonneg (gap_nonneg ..)]
    exact (gap_le y _).trans ((dist_comm ..).trans_le (hM z))
  · intro B hB T
    have k := (hc (hg.joint hB T) (hx hB T)).2.2.2.2 y
    rw [Mean.add, Mean.const_mul, Mean.sub, T.harmonic (T.harm_mem (hb.mono hB))]
    linarith

variable {C : J → Ac.{u}} [∀ j, Tensor (C j)] [∀ j, Rows (C j)]
  {S : ∀ j, LMS (C j)} {g : ∀ j, Gens (S j) K}
  {A : ∀ j, Row (C j)} {x : ∀ j, K → S j (A j)}

theorem Funded.gap_wpsh [F.NeBot] (hx : Funded F S U g x) (ho : IsOpen U)
    (hg : ∀ᶠ j in F, (S j).Pure ∧ On (S j) U (g j))
    (y : ∀ j, S j (A j)) {f : K → ℝ}
    (ht : ∀ z, pt z ∈ U → Tendsto (fun j => gap (y j) (x j z)) F (𝓝 (f z))) :
    WPSHOn U f := by
  obtain ⟨m,a,b,hm,s,hb,t⟩ := hx.debt
  have k : Spry F U (fun j z => gap (y j) (x j z)) := by
    refine hx.spry.of_le (.of_forall fun j z w => ?_)
    rw [Real.dist_eq, abs_le]
    have e := (gap_le (x j w) (x j z)).trans_eq (dist_comm ..)
    constructor <;> linarith [gap_triangle (y j) (x j z) (x j w),
      gap_triangle (y j) (x j w) (x j z), gap_le (x j z) (x j w)]
  refine pass (F := F) ho f fun ε hε => ?_
  obtain ⟨c,c0,hc⟩ := debtApproximation.{u,v} (U := U) m hε
  refine ⟨fun j z => gap (y j) (x j z) + c*(a j z - b z), ?_, ?_, ?_⟩
  · filter_upwards [hg,hm] with j hj h
    have := hj.1
    exact hc hj.2 h hb (y j)
  · have v : Spry F U (fun j z => a j z - b z) :=
      s.op₂ hb.regOn.spry (fun _ _ _ => dist_sub_sub_le ..)
    exact k.op₂ (v.nonneg_mul c0) (fun _ _ _ => dist_add_add_le ..)
  · intro z hz
    simpa using (ht z hz).add (((t z hz).sub_const (b z)).const_mul c)

omit [CompleteSpace K] [DebtAPI.{u,v}] in
theorem Funded.shift (hx : Funded F S U g x) {h} (hh : HarmOn U h) :
    Funded F S U g (fun j z => BT.shift (x j z) (h z)) where
  spry := hx.spry.op₂ hh.regOn.spry (fun j z w => by
    simpa only [BTMetric.dist_shift_shift, BTMetric.dist_shift_shift_self, LMS.mass,
      Real.sqrt_one, one_mul, Real.dist_eq] using
      dist_triangle (BT.shift (x j z) (h z)) (BT.shift (x j w) (h z)) (BT.shift (x j w) (h w)))
  debt :=
    let ⟨m,a,b,p,s,k,t⟩ := hx.debt
    ⟨m,a,b,p.mono fun _ h => h.shift hh,s,k,t⟩

end OAI.NumberTheory.Langlands.Jensen

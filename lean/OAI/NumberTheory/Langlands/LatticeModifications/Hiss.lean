module

public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil
public import OAI.NumberTheory.Langlands.LatticeModifications.Terminal
public import OAI.AlgebraicGeometry.Langlands.BerkMap

/-!
# Locally the varying part of MF comes from WB up to tiny error
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hiss

open AlgebraicGeometry.Langlands

open Topology Filter _root_.OAI.NumberTheory.Langlands.Witt
open scoped Berk Witt.Bounded.SupNorm

variable {p n : ℕ} [Fact p.Prime] {E K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  [CharP K p] [PerfectRing K p]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

local notation "B" => WB p K
local notation "M" => MF p K
local notation "N" => MF p (Ban K A)


omit [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]
  [Nontrivial A] in
private lemma small_ban {z : A →ₐ[K] K} {r} (x : Ban K A) (hx : ‖Ban.eval z x‖ < r) :
    ∀ᶠ w in 𝓝 z, ‖Ban.eval w x‖ < r := by
  have hr := (norm_nonneg _).trans_lt hx
  obtain ⟨n,a,g,h⟩ := x.approx (r/2) (by positivity)
  have iff (w : A →ₐ[K] K) : ‖Ban.eval w x‖ < r ↔ ‖w a‖ < r^(ringExpChar K ^ n) := by
    rw [← (h w).1,norm_pow,pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le
      (pow_pos (expChar_pos K _) _).ne',← dist_zero_right,← dist_zero_right]
    have hi := (h w).2.trans_lt (half_lt_self hr)
    exact ⟨fun e => (IsUltrametricDist.dist_triangle_max ..).trans_lt
      (max_lt ((dist_comm ..).trans_lt hi) e),
      fun e => (IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt hi e)⟩
  simp_rw [iff]
  exact ((Berk.continuous_eval_pt a).norm.tendsto z).eventually (gt_mem_nhds ((iff z).mp hx))

omit [CompleteSpace K] [IsAlgClosed K] in
private lemma remove (x : Bounded p K) {r} (hr : 0 ≤ r)
    (h : ∀ i < 0, ‖x.digit i‖ ≤ r) :
    ∃ y : B, ‖x - WB.toBounded y‖ ≤ r := by
  let f i := if i < 0 then x.digit i else 0
  obtain ⟨b,hb⟩ := x.eventually_digit_zero
  have hf i : ‖f i‖ ≤ r := by unfold f; split; exact h _ ‹_›; simpa
  obtain ⟨a,ha⟩ := Bounded.exists_digit (p := p) f
    ⟨b,fun i hi => by simp [f,hb _ hi]⟩ ⟨_,hf⟩
  have he : (x - a).toLaurent.Fil 0 := by
    rw [map_sub, Laurent.fil_sub_iff]
    exact fun i hi => ((ha i).trans (ite_eq_left hi)).symm
  obtain ⟨y,hy⟩ := (WB.exists_toBounded _).mpr he
  exact ⟨y,by rw [hy,sub_sub_cancel,Bounded.norm_le]; intro i; rw [ha]; exact hf i⟩

lemma drops {z : A →ₐ[K] K} (x : N) (hx : merEval p z x = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 z, ∃ y : B, ‖merEval p w x - MF.ofWB y‖ ≤ r := by
  obtain ⟨a,ha⟩ := MF.denseRange_ofBounded.exists_dist_lt x hr
  rw [dist_eq_norm] at ha
  let b (w : A →ₐ[K] K) := Bounded.map p (Ban.eval w).toRingHom (Ban.norm_eval_le w) a
  have hb w : ‖merEval p w x - MF.ofBounded (b w)‖ < r := by
    unfold b merEval
    rw [← MF.map_ofBounded,← map_sub]
    exact (MF.norm_map_le ..).trans_lt ha
  obtain ⟨d,hd⟩ := a.eventually_digit_zero
  have key (i : Set.Ico d 0) : ∀ᶠ w in 𝓝 z, ‖(b w).digit i‖ < r := by
    have hz : ‖b z‖ < r := by simpa [hx] using hb z
    have hi := (Bounded.norm_le.mp le_rfl i).trans_lt hz
    simp only [b,Bounded.digit_map] at hi ⊢
    exact small_ban _ hi
  filter_upwards [eventually_all.mpr key] with w hw
  have hn i (hi : i < 0) : ‖(b w).digit i‖ ≤ r := by
    rcases lt_or_ge i d with lt|le
    · simp [b,hd i lt,hr.le]
    · exact (hw ⟨_,le,hi⟩).le
  obtain ⟨y,hy⟩ := remove _ hr.le hn
  refine ⟨y,?_⟩
  rw [← dist_eq_norm]
  refine (IsUltrametricDist.dist_triangle_max _ (MF.ofBounded (b w)) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  have hp : ‖MF.ofBounded (b w) - MF.ofBounded (WB.toBounded y)‖ ≤ r := by
    rwa [← map_sub,MF.norm_ofBounded]
  exact max_le (hb w).le hp

def static : M →+* N :=
  MF.map p (algebraMap K (Ban K A)) (fun _ => (norm_algebraMap' _ _).le)

lemma eval_static (z : A →ₐ[K] K) (x : M) : merEval p z (static x) = x := by
  unfold merEval static
  rw [← MF.map_comp]
  have e : (Ban.eval z).toRingHom.comp (algebraMap K (Ban K A)) = .id _ :=
    RingHom.ext (Ban.eval z).commutes
  simp only [e,MF.map_id]

lemma drops_tag {z : A →ₐ[K] K} (x : N) (hx : merEval p z x = 0)
    {r : ℝ} (hr : 0 < r) (t : Tag p K) :
    ∀ᶠ w in 𝓝 z, ∃ y : B, ‖merEval p w x - MF.ofWB (t.mer * y)‖ ≤ r := by
  filter_upwards [drops (static (t.merZ⁻¹).val * x) (by rw [map_mul,hx,mul_zero]) hr]
    with w hw
  obtain ⟨y,hy⟩ := hw
  rw [map_mul,eval_static] at hy
  have ht : ‖t.merZ.val‖ ≤ 1 := by
    change ‖MF.ofWB (WB.of t.α)‖ ≤ 1
    rw [MF.norm_ofWB,WB.norm_le_one_iff]
    exact ⟨_,rfl⟩
  have := (norm_mul_le ..).trans (mul_le_mul ht hy (norm_nonneg _) zero_le_one)
  rw [mul_sub,Units.mul_inv_cancel_left,one_mul] at this
  refine ⟨y,?_⟩
  rw [map_mul]
  exact this

end OAI.NumberTheory.Langlands.LatticeModifications.Hiss

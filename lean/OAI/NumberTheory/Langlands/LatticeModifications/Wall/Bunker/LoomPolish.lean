module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.Capped
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Loom
import OAI.LinearAlgebra.Langlands.PointedCone.IntegralCone

/-!
# Polishing the loom
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar

variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

namespace Policy

open LinearAlgebra.Langlands

private def chips (B : Bunker S) (i) : ConvexCone ℝ (B.Line i) where
  carrier := {L | ∃ (α : Type) (_ : Fintype α) (P : α → B.Line i) (v : α → ℝ),
    (∀ k, RealCoeff.Rational (P k)) ∧ (∀ k, P k ∈ (B.M i).special.gd.positive) ∧
    (∀ k, 0 ≤ v k) ∧ ∑ k, v k • P k = L}
  add_mem' := by
    rintro _ ⟨α,_,P,v,r,s,h,rfl⟩ _ ⟨β,_,Q,w,r',s',h',rfl⟩
    refine ⟨α ⊕ β,inferInstance,Sum.elim P Q,Sum.elim v w,
      ?_,?_,?_,Fintype.sum_sum_type _⟩
    all_goals rintro (k|k)
    · exact r k
    · exact r' k
    · exact s k
    · exact s' k
    · exact h k
    · exact h' k
  smul_mem' := by
    rintro t ht _ ⟨α,f,P,v,r,s,h,rfl⟩
    exact ⟨α,f,P,fun k => t * v k,r,s,fun k => mul_nonneg ht.le (h k),
      by simp_rw [Finset.smul_sum,mul_smul]⟩

private lemma chip (B : Bunker S) (i) : (B.M i).special.gd.positive ≤ chips B i :=
  PointedCone.algInterior_le_of_integral fun a h =>
    ⟨Unit,inferInstance,fun _ => RealCoeff.of a,fun _ => 1,
      fun _ => RealCoeff.rational_of _, fun _ => h, fun _ => zero_le_one,
      by rw [Fintype.sum_unique,one_smul]; rfl⟩


variable (p : B.Policy)
include p

private lemma scale_for_chips {α : Type} [Finite α] {P : α → B.Line i}
    (s : ∀ k, P k ∈ (B.M i).special.gd.positive) {d} (hd : B.Jamb i d)
    (r : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ r * q ≤ ε ∧
      (∀ k, P k - B.toll i (q • d) ∈ (B.M i).special.gd.weak) := by
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), r * t ≤ ε ∧
      (∀ k, P k - t • B.toll i d ∈ (B.M i).special.gd.positive) := by
    refine Eventually.and ((continuous_const.mul continuous_id').continuousAt.eventually
      (eventually_le_nhds (by simpa))) (eventually_all.mpr fun k => ?_)
    exact ((Pattern.const _).sub ((Pattern.const _).smul continuous_id')).eventually
      (by simpa using s k)
  obtain ⟨a,b,⟨l,h⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  obtain ⟨e,w⟩ := sub ⟨l.trans hq,hq'⟩
  refine ⟨q,by exact_mod_cast hq,e,fun k => ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ,p.toll_smul hd.has]
  exact GD.positive_weak (w k)


lemma polish [ChartDimAPI R.k] [GD.TileAPI R.k] [ProperDescent R.k]
    {n} (hn : B.dim < n) {L : B.Line i} (plus : L ∈ (B.M i).special.gd.positive)
    {d} (hd : B.Jamb i d) {u ε : ℝ} (pos : 0 < u) (pos' : 0 < ε) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ a g : Fin n → B.Site → ℝ,
      (∀ t, 0 ≤ a t ∧ a t ≤ ε • d ∧ B.Bow j (EPicR.pull f.map L) (a t) (g t)) ∧
      (∀ s, u ≤ d s → ∃ t, 0 < g t s) := by
  obtain ⟨α,ft,P,v,r,s,h,rfl⟩ := chip B i plus
  obtain ⟨q,hq,e,w⟩ := p.scale_for_chips s hd (∑ k, v k) pos'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨j,f,hf,b,g,jg,data,cov⟩ := p.capped P r s (p.jamb_smul hd hq.le) w hn
    (mul_pos hq' pos)
  refine ⟨j,f,hf,fun t => ∑ k, v k • b t k,g,fun t => ⟨?_,?_,?_⟩,
    fun y hy => cov y (by simpa only [Pi.smul_apply,Rat.smul_def] using
      mul_le_mul_of_nonneg_left hy hq'.le)⟩
  · exact Finset.sum_nonneg fun k _ => smul_nonneg (h k) (data t k).1
  · calc
      _ ≤ ∑ k, v k • (q • d) :=
        Finset.sum_le_sum fun k _ => smul_le_smul_of_nonneg_left (data t k).2.1 (h k)
      _ ≤ _ := by
        rw [← Finset.sum_smul, ← Rat.cast_smul_eq_qsmul ℝ,smul_smul]
        exact smul_le_smul_of_nonneg_right e hd.nonneg
  · simp only [map_sum,map_smul]
    exact p.bow_sum _ (jg t) fun k => p.bow_smul (data t k).2.2 (h k)

end Policy

namespace Estate
variable [ChartDimAPI R.k] [GD.TileAPI R.k] [ProperDescent R.k]
variable {σ : Type} {E : B.Estate σ}

lemma Sound.loom_polish (s : E.Sound) (D : B.Ledger)
    {d x a} {u ε : ℝ} {n} (rich : E.Rich d x a)
    (pos : 0 < u) (pos' : 0 < ε) (hn : B.dim < n) :
    Nonempty ((E.loom D).Polish d x a u ε n) := by
  obtain ⟨i,hd,ha,h⟩ := rich
  obtain ⟨j,f,hf,b,g,data,cov⟩ := s.polish hn h hd pos pos'
  rw [s.pull_crown hf ha] at data
  have ha' := ha.above (below hf)
  refine ⟨fun t => a+b t,g,fun t => le_add_of_nonneg_right (data t).1,
    fun t => by gcongr; exact (data t).2.1,
    fun t => ?_,fun t => (data t).2.2.jamb.latch,fun t => ?_,cov⟩
  · have bow := (data t).2.2
    exact weak_crown (ha'.add bow.has) (by rw [s.crown_plus ha' bow.has]; exact bow.weak)
  · have bow := (data t).2.2
    exact ⟨j,bow.jamb,ha'.add bow.has,by rw [s.crown_plus ha' bow.has]; exact bow.still⟩

end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

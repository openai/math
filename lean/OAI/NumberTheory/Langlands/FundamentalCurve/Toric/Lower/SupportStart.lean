module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Spectate
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic

/-!
# Near-minimizers are supported
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
open BS

variable {F : BS (B ⊗ᵣ A)} {v : ℝ}

lemma Lower.apart_le (l : Lower p S v)
    {G : BS (C ⊗ᵣ A)} (f : Admit p S F) (g : Admit p S G)
    {t : ℝ} (ht : 0 < t) (h : t < 1) :
    F.apart G ^ 2 ≤ (F.sq - v)/t + (G.sq - v)/(1-t) := by
  have i : Admit p S (F.pad C) := (f.widen _).move _
  have k : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,h.le⟩
  have a := d_mix_sq (F.pad C) (G.widen B) 0 k
  rw [d_zero_sq, d_zero_sq, d_zero_sq, sq_pad, sq_widen] at a
  have b := (l (i.mix (g.widen B) k)).trans a
  have pos := sub_pos.mpr h
  rw [apart]
  field_simp
  linarith

open Filter _root_.Topology in
lemma Lower.support [Fintype ι] (l : Lower p S v) (s : S.Legal)
    (f : Admit p S F) :
    Support p S F (2*v - F.sq) := by
  refine ⟨f.mean s, ?_⟩
  intro E G g ε e
  let M : Set ℝ := {x | ∃ (W : Reg R) (H : BS (W ⊗ᵣ A)), Admit p S H ∧ H.sq = x}
  have ne : M.Nonempty := ⟨_, B,F,f,rfl⟩
  have vl : v ∈ lowerBounds M := by rintro _ ⟨_,H,h,rfl⟩; exact l h
  let q := sInf M
  have b : v ≤ q := le_csInf ne vl
  have m : Lower p S q := fun W H h => csInf_le ⟨v,vl⟩ ⟨W,H,h,rfl⟩
  let r (t : ℝ) := (t + (F.sq-q)/(1-t)) + (t + (G.sq-q)/(1-t))
  have c : ContinuousAt r 0 := by unfold r; fun_prop (disch := norm_num)
  have u : r 0 < G.sq - (2*v-F.sq) + ε := by simp [r]; linarith
  obtain ⟨t,x,y,z⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((gt_mem_nhds zero_lt_one).and (c.eventually (gt_mem_nhds u)))).exists
  obtain ⟨_, ⟨W,H,h,rfl⟩, n⟩ := exists_lt_of_csInf_lt ne
    (show q < q+t^2 by exact lt_add_of_pos_right _ (by positivity))
  refine ⟨W,H,h.mean s,?_⟩
  rw [apart_comm F]
  have k : (H.sq - q)/t ≤ t := by rw [div_le_iff₀ x]; linarith
  unfold r at z
  linarith [m.apart_le h f x y, m.apart_le h g x y]
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

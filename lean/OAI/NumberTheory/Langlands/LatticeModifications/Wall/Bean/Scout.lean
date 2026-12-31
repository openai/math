module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Coarse scouting for arcs

Inspection at a shallow depth without tie hypotheses. We can descend
to a node where the values are readable through such a depth and not
too large.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean

variable {Z B I : Type*} [LinearOrder I]

private lemma find (w : Bean Z B I) (h : w.Law) (D : ℝ) (a : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ z d, 0 < d → ∀ n, w.F.dim n < a → C * d ≤ w.reach z n →
        ∃ m e, d ≤ e ∧ e ≤ C*d ∧
          w.K*d ≤ w.reach z m ∧ D*e ≤ w.reach z m ∧
          ∀ b, w.x z b (w.F.idx m) ≤ e := by
  have k := zero_lt_one.trans_le h.big
  induction a with
  | zero => exact ⟨1, le_rfl, fun _ _ _ _ => by omega⟩
  | succ a ih =>
    obtain ⟨M,mp,ih⟩ := ih
    let H := w.K * M
    have kH : w.K ≤ H := le_mul_of_one_le_right k.le mp
    have mH : M ≤ H := le_mul_of_one_le_left (zero_le_one.trans mp) h.big
    let C := max H (D * H)
    have hc : H ≤ C := le_max_left ..
    refine ⟨C, h.big.trans (kH.trans hc), ?_⟩
    intro z d dp n dim deep
    let e := H * d
    have de : d ≤ e := le_mul_of_one_le_left dp.le (h.big.trans kH)
    have ec : e ≤ C*d := mul_le_mul_of_nonneg_right hc dp.le
    by_cases all : ∀ b, w.x z b (w.F.idx n) ≤ e
    · refine ⟨n,e,de,ec, (mul_le_mul_of_nonneg_right (kH.trans hc) dp.le).trans deep, ?_, all⟩
      unfold e
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_right ..) dp.le).trans deep
    push Not at all
    obtain ⟨b,hb⟩ := all
    obtain ⟨m,_,ld,mr⟩ := h.step z b n (dp.trans_le de) (ec.trans deep) hb.le
    have dep : M*d ≤ w.reach z m :=
      le_of_mul_le_mul_left (by rwa [← mul_assoc]) k
    obtain ⟨m',u,p,q,r⟩ := ih z d dp m (by omega) dep
    exact ⟨m',u,p,q.trans (mul_le_mul_of_nonneg_right (mH.trans hc) dp.le),r⟩


variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}

def Scouts (w : Bean X.param.Touch B I)
    (l : Lace X.special.gd B I) (q : Inspection X.space) (H : ℝ) : Prop :=
  ∀ (z : X.param.Touch), IsAlgClosed z.A.K →
    ∀ a : q.space z.A.R, q.over.app a = z.x →
      ∀ d : ℝ, 0 < d → H*d ≤ 1 →
        ∃ i e, d ≤ e ∧ (∀ b j, j < i → d ≤ w.x z b j) ∧
          (∀ b, w.x z b i ≤ H * d) ∧ w.Stub l q z a i e

variable {w : Bean X.param.Touch B I} {l : Lace X.special.gd B I}
lemma Inspects.scouts (h : w.Inspects l) (q : Inspection X.space) :
    ∃ H, 0 < H ∧ w.Scouts l q H := by
  obtain ⟨D,_,ex⟩ := h.exact q
  obtain ⟨C,cp,seek⟩ := find w h.toLaw D (w.F.r + 1)
  have k := zero_lt_one.trans_le h.big
  refine ⟨w.K * C,mul_pos k (zero_lt_one.trans_le cp),?_⟩
  intro z Z a ha d d₀ hr
  obtain ⟨n,nd,nr⟩ := h.start z
  obtain ⟨m,e,de,cost,deep,rd,all⟩ :=
    seek z d d₀ n (Nat.lt_succ_of_le nd)
      (le_of_mul_le_mul_left (by rw [← mul_assoc]; exact hr.trans nr) k)
  refine ⟨_, e, de, ?_, ?_, ex z Z a ha e (d₀.trans_le de) m rd all⟩
  · exact fun b j hj => le_of_mul_le_mul_left (deep.trans (h.skip z b m j hj)) k
  · exact fun b => ((all b).trans cost).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans cp) h.big) d₀.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean

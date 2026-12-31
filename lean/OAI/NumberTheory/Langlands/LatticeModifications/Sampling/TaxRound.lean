module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Taxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Booth.Delegates.Delegate
import OAI.NumberTheory.Langlands.AG.RealCoeff.RealBetween
import OAI.NumberTheory.Langlands.AG.Cup.Repeat

/-!
# From rational to real positive budgets

Rounding upwards in weak order, to keep simultaneous control.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory Filter Topology

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {s : Y.special.gd.Pixel} {L M : s.gd.lineR}
variable {X : Type} [MulAction R.JAll X] {W : World C σ X}
variable {ct : Y.Activation r C} {crest : Y.Crest ct}
variable {vertical : Tariff Y D C} {Z : Set (Y.space F.ring)}

private lemma loosen (h : M - L ∈ s.gd.weak) :
    (W.counter crest s vertical Z L).Delegates (W.counter crest s vertical Z M) where
  ball := rfl
  safe ha := ha
  tape hb := by
    obtain ⟨t,w,α,V,u,g,h',l,p⟩ := hb
    exact ⟨t,w,α,V,u,g,h',by simpa using s.gd.weak.add_mem h l,p⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k] [NeZero O.level]
variable {d : ℕ}

structure SoundTax (Y : Deck O σ) (d : ℕ) (s : Y.special.gd.Pixel) : Prop where
  stage : Cup.Stage O.spAct.gd s.gd (s.inc ≫ Y.special.map)
  dim : DimLE s.space (S.overhead O.level + d)
  effective (z : ECy s.space (S.overhead O.level + d)) : Y.Wet s z → z.Effective

variable [Cup.API R.k]

private lemma scale_bound
    (h : SoundTax Y d s) (lp : L ∈ Cup.port _)
    (lw : L ∈ s.gd.weak)
    (mp : M ∈ Cup.port _) (mw : M ∈ s.gd.weak)
    {b : ℝ} (g : b • L - M ∈ s.gd.weak) {wt I} (t : taxes Y r d s L wt I) :
    0 ≤ I ∧ ∃ I', taxes Y r d s M wt I' ∧ I' ≤ b ^ d * I := by
  obtain ⟨μ,n,z,rfl,e,w,rfl⟩ := t
  have k := e.valid.laws.toCovariant
  have f := h.effective z w
  refine ⟨k.replicate_nonneg h.stage h.dim lp lw _ f, _,
    ⟨μ,_,z,rfl,e,w,rfl⟩, ?_⟩
  rw [← μ.cup.replicate_smul]
  exact k.replicate_mono h.stage h.dim mp ((Cup.port _).smul_mem _ lp) mw g _ f

lemma World.fair_of_rational {V : ℝ → Prop}
    (h : SoundTax Y d s) (port : Cup.port s.gd = ⊤) (pos : L ∈ s.gd.positive)
    (rat : ∀ (M : s.gd.lineR), RealCoeff.Rational M → M ∈ s.gd.positive →
      (W.counter crest s vertical Z M).Fair V (taxes Y r d s M) d) :
    (W.counter crest s vertical Z L).Fair V (taxes Y r d s L) d := by
  intro ξ hξ ε hε c₀
  let f (b : ℝ) := b * b ^ d
  have ev : ∀ᶠ b in 𝓝[>] (1 : ℝ), f b < 1 + ε :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [f]))
  obtain ⟨b,eb,b1⟩ := (ev.and self_mem_nhdsWithin).exists
  have hb : 0 < b - 1 := sub_pos.mpr b1
  have g : b • L - L ∈ s.gd.positive := by
    simpa [sub_smul] using s.gd.positive.smul_mem hb pos
  obtain ⟨M,rM,m₁,m₂⟩ := RealCoeff.exists_rational_between g
  have pm : M ∈ s.gd.positive := by simpa using s.gd.positive.add_mem m₁ pos
  have q := (loosen (GD.positive_weak m₁)).fair (rat M rM pm)
  obtain ⟨c,d',hc,hd,vc,vd,T,e⟩ := q ξ hξ (b-1) hb c₀
  refine ⟨c,d',hc,hd,vc,vd,T, ?_⟩
  filter_upwards [e] with j hj
  obtain ⟨P,hp,cost,serve⟩ := hj
  refine ⟨P,hp,?_,serve⟩
  intro wt I t
  obtain ⟨nn,I',t',k⟩ := scale_bound h (by simp [port]) (GD.positive_weak pos)
    (by simp [port]) (GD.positive_weak pm) (GD.positive_weak m₂) t
  refine le_trans (cost _ _ t') ?_
  rw [add_sub_cancel]
  refine le_trans (mul_le_mul_of_nonneg_left k (le_trans zero_le_one (sub_pos.mp hb).le)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right eb.le nn

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Spacing
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Loam
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mist
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Amplify

/-!
# Upper energy bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}


private lemma near_coat (F : Score L) {ε} (hε : 0 < ε) :
    ∃ b : s.Feed, NearFix F b.coat ε 33 := by
  obtain ⟨X,hx,dx⟩ := fine_dew.near F hε
  obtain ⟨Y,hy,dy⟩ := s.rough.near F hε
  have d := dx.mul (dy.mul dy)
  have p := d.mul d
  have z := d.mul p
  have dp := (p.mul z).mul (z.mul z)
  norm_num at dp
  exact ⟨⟨_,d.sunny,d.ink_one,hx.mul_right _, s.price_pair dx.sunny dy.sunny hy dy.sunny hy⟩,dp⟩

private lemma lsc (hf : Sunny F) {u : ℕ → Score L} (hu : ∀ n, Sunny (u n)) {a b}
    (ha : Slim F a) (hb : ∀ n, Slim (u n) b)
    (ht : Tendsto (fun n => ink (u n-F)) atTop (𝓝 0)) :
    s.price F ≤ liminf (fun n => s.price (u n)) atTop := by
  have sub (X : Score L) : support (pale X) ⊆ support ⇑X :=
    fun _ h e => h (by simp [pale_apply,e])
  refine s.laws.lsc ((slab_compact ..).union (slab_compact ..))
    _ _ (pale_signal _) hf.pos (fun _ e => Or.inl (ha (sub F e)))
    (fun n => ⟨pale_signal _,(hu n).pos,fun _ e => Or.inr (hb n (sub _ e))⟩) ?_
  refine ht.congr fun n => ?_
  rw [ink]
  congr 1; funext x
  rw [coe_sub,Pi.sub_apply, ← (hu n).lift, ← hf.lift, ←Complex.ofReal_sub, Complex.norm_real]

lemma upper (hf : Sunny F) : s.price F ≤ s.Q F := by
  obtain ⟨e,-,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose b h using fun n => s.near_coat F (he n)
  obtain ⟨a,ha⟩ := slim F
  refine (s.lsc hf (fun n => hf.mul (h n).sunny) ha
    (fun n => ha.mul (h n).slim) ?_).trans ?_
  · have ht' := ht.const_mul 33
    rw [mul_zero] at ht'
    exact squeeze_zero (fun _ => ink_nonneg _) (fun n => (h n).error.le) ht'
  · exact le_trans (liminf_le_liminf (Eventually.of_forall fun n => (b n).damp hf))
      (liminf_const _).le

lemma fin (hf : Sunny F) (h : Fine F) : s.price F ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [s.Q_eq h]; exact ENNReal.ofReal_ne_top) (s.upper hf)

lemma test (hf : Sunny F) (hp : s.price F ≠ ∞) (hg : Sunny G) (h : Fine G) :
    0 ≤ s.fee F + s.q G + 2*s.pair F G := by
  have k := s.upper hg
  rw [s.Q_eq h] at k
  have ke := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
  rw [ENNReal.toReal_ofReal (s.q_pos G)] at ke
  exact (s.variational hf hg hp (s.fin hg h) h).trans (add_le_add (add_le_add le_rfl ke) le_rfl)

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

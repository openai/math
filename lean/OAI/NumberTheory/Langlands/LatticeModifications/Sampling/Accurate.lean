module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rudder
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG

/-! # Steering leading coefficients -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite Topology

variable {i : Fin d}

variable [NeZero O.level] {t : Fin d → ℝ}

lemma Axis.steer (a : Axis H (le_refl d)) (h : River H W ct ℓ u)
    {x : Rider W ct ℓ a.toFace} (hx : u x.site < m)
    (ht : N.Level d t) (sees : x.Sees t) (v : Fin d → F.K)
    (vg : ∀ i, ‖v i‖ = Real.exp (-t i)) :
    ∃ y : Rider W ct ℓ a.toFace, u y.site < m ∧ y.root = x.root ∧ y.red = x.red ∧
      y.Sharp t ∧ ∀ i, ‖y.val (a.wire.val i) - v i‖ < Real.exp (-t i) := by
  let d i := v i - x.val (a.wire.val i)
  have g i : ‖d i‖ ≤ Real.exp (-t i) := by
    rw [show d i = _ + -_ from sub_eq_add_neg ..]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (vg i).le (by rw [norm_neg]; exact sees i))
  obtain ⟨y,b,l,near,r,e,_,p⟩ := a.stroke h hx (wheel 0 d 0) rfl (by
    rintro (_|(i|i))
    · exact (norm_zero (E := F.K)).trans_lt zero_lt_one
    · exact (g i).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ht.pos i.isLt)))
    · exact (norm_zero (E := F.K)).trans_lt zero_lt_one)
  have m i : ‖y.val (a.wire.val i) - v i‖ < Real.exp (-t i) := by
    have f : y.val (a.wire.val i) = x.val (a.wire.val i) + d i * b :=
      p (some (.inl i))
    rw [show y.val _ - v i = d i * (b-1) by rw [f]; unfold d; ring,norm_mul]
    exact (mul_le_mul_of_nonneg_right (g i) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (Real.exp_pos _) (dist_eq_norm b 1 ▸ near))
  refine ⟨y,l,r,e,fun i => ?_,m⟩
  rw [←vg]
  exact norm_same (by rw [vg]; exact m i)

lemma Workshop.accurate
    (w : Workshop W ct P Z B N ℓ m u) {n} (proper : H.Proper n)
    (axles : Axled B) (h : River H W ct ℓ u) :
    (glass B ct W ℓ).Accurate (VG F.K) N (fun g => u g.site) m := by
  intro t ht vg k low le
  obtain ⟨a,h₀,x,s,l⟩ := w.rider_axis proper axles ht low le
  choose v hv using vg
  obtain ⟨y,l,_,_,sharp,_⟩ := a.steer h l ht s v hv
  exact ⟨y.glimpse h₀,sharp,l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

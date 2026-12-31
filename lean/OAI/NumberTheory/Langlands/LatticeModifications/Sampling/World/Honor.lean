module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.Cash
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Correct
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.ShortReady
import OAI.AlgebraicGeometry.Langlands.FrameSlope

/-! # Eligible tapes from waves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World

open AlgebraicGeometry.Langlands
open Wall MulOpposite Berk

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {X : Type} [MulAction R.JAll X] {W : World C σ X}
variable {ct : Y.Activation r C} {crest : Y.Crest ct} {s : Y.special.gd.Pixel}
variable {w : S.Panel → ℝ} {u : X → EReal}
variable {B : Budget Y.special} {V : Charge D C σ}

lemma Fixed.mono {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    {d : D.Stone} {a : C.FlatArc A} {v : F.FlatVec σ A}
    (h : Fixed ct s d a v) {t} (st : s ≤ t) :
    Fixed ct t d a v :=
  h.imp fun _ h => ⟨AG.GD.Pixel.le_iff.mp st h.1,h.2⟩

variable (hu : W.Wind crest s w u) (hc : Credit crest B V)
variable {d : D.Stone} {m : ℝ} {v : X → ℝ}
variable (eq : ∀ {x f r}, W.has f r x → v x = clip m (u x + ↑(V d f r)))
variable (hw : W.Valid)

include hu in
lemma Wind.ne (x : X) : u x ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (hu.bound.choose_spec x)).ne'

include hw hc eq

private lemma eq_smul (i : R.JAll) {x f r} (h : W.has f r x) :
    v (i • x) = clip m (u (i • x) + ↑(V (op i • d) f r)) := by
  rw [eq (hw.has_smul h i),hc.natural]

include hu

private lemma honor_flat
    {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    {a : C.FlatArc A} {y : F.FlatVec σ A} {g}
    (i : R.JAll) (h : W.Test ct s (op i • d) a y g) :
    WPSHOn (inner F.K A) fun z => -v (i • g z) := by
  have hwv := hu.flat h i
  have covered (x) (hx) := (hwv 0 x hx).covered
  have harm := hc.flat h.curve _ a y h.still (h.fixed.mono le_top)
  simp_rw [fun z => eq_smul hc eq hw i (h.has z)]
  let c z := V (op i • d) (a.eval z) (y.atPt z)
  simpa only [zero_sub] using (wpsh_clip_correct (c := c) (q := fun _ => 0) (m := m)
    (fun _ => hu.ne _) hwv
    (fun x h => (HarmAt.const _).wpshAt (covered x h))
    (fun x h => by simp only [zero_sub]; exact (harm x h).neg.wpshAt (covered x h)))


variable {Z : Set (Y.space F.ring)} {D' : Budget Y.special}

theorem honor [ReadingAPI] [MotionAPI]
    (hl : W.Local ct Z d m v)
    (enough : ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}, Over b s → (b.event r).Nonempty →
      0 ≤ D' b ∧ b.backdrop.cash w + B b ≤ D' b) :
    W.Tape crest s Z D' d m v where
  loc := hl
  flat := honor_flat hu hc eq hw
  sweep := by
    intro K T b hb _ j
    refine (((hu.sweep hb j).and (hc.sweep j)).and (j.short_ready ct)).mono ?_
    rintro U δ a ⟨⟨f,k⟩,ready⟩ i hd z x hx
    obtain ⟨g,hj,hg,ps⟩ := f hd hx i
    obtain ⟨t,h,budget,harm,form⟩ := k hd
    refine ⟨g,hj,hg,fun ρ _ full q hq => WPSHOn.mono ?_ full.inside⟩
    have covered (p) (hp) := (ps 0 p hp).covered
    obtain ⟨nd,cost⟩ := enough hb ⟨_,hd⟩
    let α := b.backdrop.angles w
    let c (y : a.Spot) := a.path.current w y + (h y + a.Γ.slope t (pt y))
    have formula (y : a.Spot) :
        v (i • g y) =
          clip m ((u (i • g y) - ↑(a.path.current w y)) + ↑(c y)) := by
      obtain ⟨f,r',has,fr⟩ := hj y
      dsimp only [c]
      rw [eq_smul hc eq hw i has,form _ _ _ fr,EReal.coe_add]
      simp [← add_assoc,EReal.sub_add_cancel]
    simp_rw [formula]
    refine wpsh_clip_correct ?_ ps ?_ ?_
    · intro y e
      apply hu.ne (i • g y)
      change u (i • g y) - ↑(a.path.current w y) = ⊥ at e
      rw [← EReal.sub_add_cancel (b := a.path.current w y) (a := u _), e, EReal.bot_add]
    · exact fun p hp => a.Γ.wpsh_slope (covered p hp) R.p R.periodic (nd.trans hq)
    intro p hp
    have hn : 0 ≤ ∑ k ∈ U, (q + -(α + t)) k := by
      simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib,
        α,budget,b.backdrop.sum_angles w a.sub]
      linarith
    refine ((a.Γ.wpsh_slope (covered p hp) R.p R.periodic hn).add_harm
      (harm p hp).neg).congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [c]
    rw [CFF.Frame.slope_add,CFF.Frame.slope_neg,CFF.Frame.slope_add,
      ready.current w a.follows]
    dsimp only [α]
    ring

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World

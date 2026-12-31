module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Screen.Monday
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
namespace Wall.WT
open AG AG.Space

variable [ChowBM R.k] [Biv (Space R.k)]
    {d : Dial S σ} {i : R.I} {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {F : Matinee (A.alcove d)}

def Chamber.screen [R.Valid] (H : Chamber A d i j e p)
    (v : F.Valid) {x : Input S i a} {w} (s : p x w) :
    w.Screen F where
  ok := v
  valid := H.valid _ _ s
  echo l := amount p (F.wage l) x
  receipt _ := H.receipt (v.trusted _) x s

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    (C : Canvas A.D)

/-- Calibrated charge polynomial on horizontal coordinates.
Linear on marked coinvariants, with arbitrary canvas for continuous weights. -/
def feature (p : Prescription A σ i) (F : Matinee (A.alcove d)) :
    MarkCH C.rep (S.profile i).word →ₗ[ℂ] MvPolynomial σ ℂ :=
  (spool F.dim).toLinearMap.comp (LinearMap.pi fun l => strike C p (F.wage l))

lemma feature_degree (z) : (feature C p F z).totalDegree ≤ F.dim :=
  Film.degree _ _

namespace Chamber
variable [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
variable (H : Chamber A d i j e p)
include H

section
variable (v : F.Valid)
include v

theorem feature_inject {x : Input S i a} {w} (s : p x w) (y) :
    feature C p F (MarkCH.inject C.rep x y) = (H.screen v s).image C y :=
  congrArg (spool F.dim) (funext fun l => H.strike_inject C (v.trusted l) x y)

lemma feature_continuous (x : Input S i a) :
    Continuous (fun y => feature C p F (MarkCH.inject C.rep x y)) := by
  obtain ⟨_,s,_⟩ := H.supply x
  simp_rw [H.feature_inject C v s]
  exact ((H.screen v s).image C).continuous

/-- Any menu and house read `feature` on the step-weighted input.
Use e.g. with the booked loads on sufficiently refined rigs. -/
theorem feature_menu {x : Input S i a} {w} (s : p x w)
    {P t k} (m : w.Menu P t k) {X} {h : (A.alcove d).shelf.Active X}
    (r : w.House P t k (A.alcove d) h) (c) :
    feature C p F (MarkCH.inject C.rep x (C.embark (P.step c))) =
      Offer.plate r c (F.showAt X) := by
  rw [H.feature_inject C v s]
  exact (H.screen v s).shows C m r c

lemma feature_rune (l z) :
    runeAt 0 l (feature C p F z) = strike C p (F.wage l) z := by
  induction z using induction_inject C with
  | g a x y =>
    obtain ⟨_,s,_⟩ := H.supply x
    rw [H.feature_inject C v s,(H.screen v s).rune_image C (H.fine s),
      H.strike_inject C (v.trusted l)]
    rfl
  | z => simp
  | add _ _ ix iy => simp [ix,iy]
  | smul _ _ ix => simp [ix]

lemma feature_negligible (x : Input S i a) (h : Negligible j e x) (y) :
    feature C p F (MarkCH.inject C.rep x y) = 0 := by
  refine rune_ext (fun l => ?_)
  rw [H.feature_rune C v, H.strike_zero C (v.trusted _) x h,map_zero]

end

theorem feature_estimate (g : (A.alcove d).Scaffold) (x : Input S i a) :
    ∃ (t : RateTag) (r K : ℝ), t.j = j ∧ 0 < r ∧ 0 ≤ K ∧
      ∀ {F : Matinee (A.alcove d)}, F.Valid →
      ∀ {z u l m s}, Box (orthant σ) 1 r z u l m s →
        ∀ y, ‖runeAt u l (feature C p F (MarkCH.inject C.rep x y))‖ ≤
          K * (rateCap t l.length F.dim r m s * F.mass z) * ‖y‖ := by
  obtain ⟨w,pays,issued⟩ := H.supply x
  have f := H.fine pays
  obtain ⟨t,r,K,tj,rp,k,v⟩ := (H.valid _ _ pays).rate g f issued
  refine ⟨t,r,K,tj,rp,k, ?_⟩
  intro F h z u l m s box y
  rw [H.feature_inject C h pays]
  exact (H.screen h pays).estimate C f g v box y

end Chamber
end Wall.WT
end OAI.NumberTheory.Langlands.LatticeModifications

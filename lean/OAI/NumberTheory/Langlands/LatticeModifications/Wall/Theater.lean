module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Feature
public import OAI.NumberTheory.Langlands.LatticeModifications.Cinema

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]

namespace Wall.Ordnance.ChartBook.Stand.Cinema

variable {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {n : Seal.Mode} {D : ℕ} {a : b.Stand P}
    (h : a.Cinema n D)
    {X : A.Rig} (g : b.shelf.Active X)
include h g

omit [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem] in
lemma stable_wage (l) {s} (e : (b.q X).dir.Eligible s) :
    IsCharge (C := (P.sec n).C.triCat) (fun Y => (a.matinee n D Y).wage l X s) :=
  h.pays.isCharge g (e.scaleGloss g.healthy.valid l)

omit [TillLaw] [Collapse.RateTheorem] in
/-- Collapse of measurement plates on any paid rig.
The bare-object horizontal value is exactly the limit of paid-plate
readings on representatives of its lift, restricted to horizontal
directions.
-/
theorem collapse_plate
    {S' : Shape R} {B : Ordnance S'} {τ : Type} [Finite τ]
    {w : B.Offer τ} {L t k f} (r : w.Serve L t k f b g) (c)
    {Y Z} (u : (a.book X).Pull n Y Z) :
    Tendsto (fun i => watch (b.q X).dir.old
      (Offer.plate r c (fun s => (a.book X).till.register.read s (Z i))))
        UFrame.omega.f (𝓝 (Offer.plate r c ((a.matinee n D Y).showAt X))) := by
  unfold Offer.plate
  simp_rw [map_sum,map_smul]
  exact tendsto_finsetSum _ (fun j _ =>
    tendsto_const_nhds.smul ((h.booth g).collapse u (r j).eligible))

end Wall.Ordnance.ChartBook.Stand.Cinema

namespace Wall.WT
open AG AG.Space

variable [ChowBM R.k] [Biv (Space R.k)]
    {d : Dial S σ} {i : R.I}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {F : Matinee (A.alcove d)}
variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    (C : Canvas A.D)
variable [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]

variable (H : Chamber A d i j e p)
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {n : Seal.Mode} {D : ℕ}
    {a : (A.alcove d).Stand P} (h : a.Cinema n D)
include H h

theorem Chamber.feature_charge (z) :
    IsCharge (C := (P.sec n).C.triCat) (fun Y => feature C p (a.matinee n D Y) z) := by
  intro X Y Z g
  dsimp only
  refine rune_ext fun l => ?_
  rw [map_add,H.feature_rune C (h.matinee_valid Y),
    H.feature_rune C (h.matinee_valid X),H.feature_rune C (h.matinee_valid Z)]
  simpa only [one_mul] using H.linear C 1 1
    ((h.matinee_valid Y).trusted l) ((h.matinee_valid X).trusted l) ((h.matinee_valid Z).trusted l)
    (fun _ _ e => by rw [one_mul,one_mul]; exact h.stable_wage e.1 l e.2 g) z

end Wall.WT
end OAI.NumberTheory.Langlands.LatticeModifications

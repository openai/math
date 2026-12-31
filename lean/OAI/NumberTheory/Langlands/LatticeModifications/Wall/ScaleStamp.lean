module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Strike

/-!
# Compatibility of finite chamber measurement with WT

The strike of WT at any trusted stamp (thus including continuous
extensions) is exactly the stable evaluation of the finite-refinement
measurement, on step weights.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Ordnance Plaques Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}

def germFollow {ι κ : Type*} {l : Filter ι} {r : Filter κ} (f : κ → ι)
    (h : Tendsto f r l) : Germ l ℂ →ₗ[ℂ] Germ r ℂ where
  toFun g := g.compTendsto f h
  map_add' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn; rfl
  map_smul' c x := by induction x using Germ.inductionOn; rfl

namespace Ordnance.ChartBook

variable {b : A.ChartBook σ} {μ : b.Stamp}

lemma Scaffold.season (g : b.Scaffold) : b.season.NeBot := by
  have := g.ample
  refine ⟨fun h => ?_⟩
  obtain ⟨_,ha,e⟩ := (g.active.and ((in_season (b := b) (fun _ => False)).mp
    (by rw [h]; simp))).exists
  exact e ha ⟨fun _ => 0,by simp⟩

def fixed (b : A.ChartBook σ) : ℂ →ₗ[ℂ] b.Prices where
  toFun := Germ.const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Scaffold.inj (g : b.Scaffold) : Function.Injective b.fixed := by
  have := g.season
  exact fun _ _ => Germ.const_inj.mp


namespace Trusted

variable (t : b.Trusted μ)
include t

def set (s : b.Spot) : b.Spot :=
  ⟨s.rig,s.active,⟨μ s.rig, t.blend s.active⟩⟩

def consult : b.Prices →ₗ[ℂ] b.Prices :=
  germFollow t.set (tendsto_comap_iff.mpr high)

variable {w : A.Offer σ} (v : w.Valid b) (g : b.Scaffold)
include v g

lemma consult_ask {c} (h : A.D.plaques.Coin w.U w.O c) (δ) :
    t.consult ((w.leaf δ c).ask b) = b.fixed ((w.leaf δ c).price μ) := by
  refine Germ.coe_eq.mpr (show (fun s => (w.leaf δ c).report (t.set s)) =ᶠ[b.season] _ from ?_)
  filter_upwards [high.eventually (v.docks g δ h)] with s i
  obtain ⟨a⟩ := i s.active
  exact ((w.leaf δ c).report_eq (v.unique _ h) (t.set s) a).trans (Leaf.price_eq t a.leg).symm

lemma consult_fare (e : AfterFine A.D w.CanTest) {f} (p : w.Receipt μ f) :
    t.consult ∘ₗ w.fare b = b.fixed ∘ₗ f.toLinearMap ∘ₗ A.D.plaques.launch := by
  apply e.step_ext
  intro V co c h hs
  change t.consult (w.fare b (A.D.plaques.bit hs)) = b.fixed (f (A.D.plaques.chip hs))
  rw [v.fare_bit e g co h le_rfl,p.read v t co h le_rfl,← smul_eq_mul,
    map_smul,map_smul,map_sum,map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun δ _ =>
    t.consult_ask v g (h.2.pay v.patrol v.co h.1) δ)

end Trusted
end Ordnance.ChartBook

namespace WT
variable [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem Chamber.tally_stamp
    (H : Chamber A d i j e p) (g : (A.alcove d).Scaffold)
    {μ} (t : (A.alcove d).Trusted μ) (C : Canvas A.D)
    (x : Input S i a) (z) :
    t.consult (tally d p (MarkCH.inject A.D.stepRep x z)) =
      (A.alcove d).fixed (strike C p μ
        (MarkCH.inject C.rep x (C.inc (A.D.plaques.launch z)))) := by
  obtain ⟨_,w,_⟩ := H.supply x
  have := (H.fine w).valid
  rw [H.tallies g x w z,H.strike_inject C t,wide_inc]
  exact DFunLike.congr_fun (t.consult_fare (H.valid x _ w) g (H.fine w) (H.receipt t x w)) z

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelParcel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Label
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Legible

/-!
# Letters across translation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open Set _root_.CategoryTheory AG Space Mint uBranch isoJet Filter

variable {R : Roster} {S : Shape R} {q r : Eon} {a b : ℕ}
  (lo : q.Valid S a) (hi : r.Valid S b) (le : q ≤ r)
  (i : R.I) (j : R.JAll) (hj : (j i).Allows a b)
  (et : (j i).Stamp r.t q.t)

abbrev pony (lo : q.Valid S a) (hi : r.Valid S b) (le : q ≤ r)
    (i : R.I) (j : R.JAll) (hj : (j i).Allows a b)
    (et : (j i).Stamp r.t q.t) :
    Transfer (lo.height i) (hi.height i) (lo.pathFall hi le i) :=
  stampTransfer _ _ hj et _ _

lemma pony_aligned {A : R.Alg} [PerfectRing A R.p] (x : Badge S A) :
    (lo.pony hi le i j hj et).Aligned
      (lo.labelPage i x) (hi.labelPage i (j • x)) where
  atlas := by
    rw [over_labelPage, over_labelPage]
    have e := GD.sameObj (F := (hi.pathMap i).trans (lo.pathFall hi le i))
      (F' := (S.forgetMap _).trans (lo.pathMap i)) (lo.pathFall_arr hi le i)
    refine Eq.trans ?_ (congrArg (·.app ((j • x).low _)) e.symm)
    exact congrArg (lo.path i).app (Shape.forget_forget _ _ _).symm
  result := by rw [result_labelPage, result_labelPage, x.pole_smul]; rfl
  key := by
    rw [key_labelPage]
    let K := ofGauge (q.t : ℕ∞) (latSpace.std R.p R.n R.E A)
      (ghostGauge.rat (x.g i))⁻¹
    have e (d : isoJet R.p R.k R.n R.E r.t A)
        (ed : d = ofGauge _ (latSpace.std _ _ _ _) (ghostGauge.rat ((j • x).g i))⁻¹)
        (h) : K = castAfter (stampJet (j i) q.t A) d h := by
      subst d
      unfold stampJet
      erw [castAfter_ofGauge, x.smul_g, map_mul, Ground.rat_ratConst, mul_inv_rev,
        inv_mul_cancel_right]
    exact e _ (hi.key_labelPage i (j • x)) _

variable [ReelBase R] [ChowBM R.k] [Biv (Space R.k)]
  [TrayAPI R.p R.k R.n R.E]

variable {lo hi le i j hj et} in
def ponyLetter {v : (lo.pony hi le i j hj et).span.Valid} (p : Parcel v) :
    lo.Letter hi i j (α := Unit) some where
  leg := p.leg
  sub := p.sub
  link hA z x over := by
    apply lo.link_sight i hi
    · exact ((Shape.forget_forget _ _ _).symm.trans
        (congrArg (S.forget (l_le le)).app over)).trans (p.leg.base _).symm
    rw [p.pipe]
    refine Transfer.ferry_sight hA (fun k => ?_) v _
    rw [mul_smul]
    exact lo.pony_aligned hi le i j hj et _

variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ReelTrim R] [Zariski S.auxiliary]
  [Transfer.Courier R.p R.k R.n R.E]
  [TransferLaw R.p R.k R.n R.E]

include hj in
lemma letter : ∀ᶠ r : Eon in atTop, ∀ hi : r.Valid S b,
    ∃ d : lo.Letter hi i j (α := Unit) some,
      ∀ (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a),
        d.map.pull (lo.legend i e x) =
          hi.legend i e (x.post (bounded.translate _ hj) rfl) := by
  let t := hj.choose
  let s : Eon := ⟨q.t + t + t + 1, 1, 1⟩
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop s] with r le es
  intro hi
  have et : (j i).Stamp r.t q.t := by
    refine ⟨t,hj.choose_spec.1, le_trans ?_ (t_le es)⟩
    exact_mod_cast Nat.le_succ _
  have h : (lo.pony hi le i j hj et).Comparison 1 := TransferLaw.stamp ..
  obtain ⟨p⟩ := parcel h.valid
  exact ⟨ponyLetter p,p.legend h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

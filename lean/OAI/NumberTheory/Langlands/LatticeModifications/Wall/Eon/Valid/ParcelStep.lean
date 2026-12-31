module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelParcel

/-!
# Across a reel step
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open Set _root_.CategoryTheory AG Space uBranch Mint

variable {R : Roster} [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {S : Shape R} {a : ℕ} {q : Eon}
  {r : Eon} (lo : q.Valid S a) (hi : r.Valid S a)
  (le : q ≤ r) (i : R.I)

abbrev trotter (lo : q.Valid S a) (hi : r.Valid S a)
    (le : q ≤ r) (i : R.I) :
    Transfer (lo.height i) (hi.height i) (lo.pathFall hi le i) :=
  lowerTransfer _ _ _ _ _ (le_refl a) (t_le le) _ _

lemma trotter_down {v : (lo.trotter hi le i).span.Valid} (p : Parcel v) :
    p.leg = lo.down hi le i Unit := by
  apply Reed.Map.eq_of_picked
  intro A hA x z d
  cases d
  refine Iff.trans ?_ (lo.picked_down hi le i hA x z ()).symm
  have b {z} (t : palette.Picked (p.leg.f.app x) z ()) :=
    t.over.symm.trans (p.leg.base x)
  have b' {w} (t : palette.Picked x w ()) :=
    congrArg (S.forget (l_le le)).app t.over.symm
  constructor
  · intro t
    have l := (lo.tap_picked i _ _ z.val.1 _).mpr ⟨z,t,rfl⟩
    rw [p.pipe] at l
    obtain ⟨d,k,h,hz,_⟩ := ((Transfer.ferries v).picked hA _ _ _).mp l
    have h' : palette.Picked ((hi.pipe i Unit).app x) d () := h
    obtain ⟨w,t',rfl⟩ := (hi.tap_picked ..).mp h'
    exact ⟨w,t',Subtype.ext (Prod.ext hz ((b' t').trans (b t).symm))⟩
  · rintro ⟨w,t,rfl⟩
    let z := (lo.lower hi le i).app w
    have l : palette.Picked ((lo.pipe i Unit).app (p.leg.f.app x)) z.val.1 () := by
      rw [p.pipe]
      exact ((Transfer.ferries v).picked hA _ _ _).mpr
        ⟨w.val.1,(),(hi.tap_picked ..).mpr ⟨w,t,rfl⟩,rfl,rfl⟩
    obtain ⟨z',t',f⟩ := (lo.tap_picked ..).mp l
    have e : z' = z := Subtype.ext (Prod.ext f ((b t').trans (b' t).symm))
    change palette.Picked _ z _
    exact e ▸ t'

variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ReelTrim R] [Zariski S.auxiliary]
  [Transfer.Courier R.p R.k R.n R.E]
  [TransferLaw R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]

lemma parcel_step (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) :
    (lo.step hi le i Unit).pull (lo.legend i e x) = hi.legend i e x := by
  have h : (lo.trotter hi le i).Comparison 1 := TransferLaw.lower ..
  obtain ⟨p⟩ := parcel h.valid
  have eqn : deliver p.sub = lo.step hi le i Unit :=
    Node.by_arr (congrArg (fun g : lo.Leg hi i => g.eqv.map.arr) (lo.trotter_down hi le i p))
  rw [← eqn]
  exact (p.legend h e x).trans (congrArg (hi.legend i e) (x.post_id bounded.proper.rep))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

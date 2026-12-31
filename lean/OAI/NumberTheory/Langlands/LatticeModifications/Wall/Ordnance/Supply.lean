module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Calibrated.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.AreaTaxes
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Service
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hugs

/-!
# Supply theorem: ordinary service to Keeper
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space GD Wall Campaign Sampling

namespace Wall.Ordnance

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Ordnance S}
  {X : A.Rig} {C : Scene S F} {t : unitBall F.K}
  (h : A.Active C t) (k : X.M.Calibrated X.r t C)

private lemma cling {s : X.farm.special.gd.Pixel} (d)
    (hb : VDivR.BoundedBy d (ptMap X.farm.spIncl '' s.set)) {m : ℝ} (hm : 0 < m) :
    ∃ Z : Set (X.M.space F.ring), X.M.deck.Clings Z s ∧
      ∀ a (f : C.Framed), m < X.M.post X.r t C d a f.strings → (h.play X k).pt a f 0 ∈ Z := by
  refine ⟨_,hugs hb hm (fun _ hx => hx),?_⟩
  intro a f b
  have arr : X.M.Arrived X.r t f.pilot a _ := ((h.play X k).arrived a f 0).layer
  refine ⟨_,k.pos,(arr.touch k.pos).hx,?_⟩
  exact b.le.trans (DFunLike.congr_fun (k.read_spec f arr) d).le

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [AreaAPI R]
  {H : X.farm.Crop} {θ : X.farm.Current S.dim} {μ : X.O.Tax}
  (mint : H.Minted S.dim θ μ) (hp : X.farm.SpecialPure S.dim)

include mint hp

private lemma bound (d) : ∃ B, ∀ a : X.farm.param.Touch, |a.eval d| ≤ B := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => |(H.row i).eval d|)).bddAbove
  have b i := hB (Set.mem_range_self i)
  refine ⟨B, fun a => abs_le.mpr ⟨?_,?_⟩⟩
  · obtain ⟨i,-,u⟩ := mint.dominant hp a (-d)
    rw [map_neg,map_neg,neg_le_neg_iff] at u
    exact (abs_le.mp (b i)).1.trans u
  · obtain ⟨i,-,u⟩ := mint.dominant hp a d
    exact u.trans (abs_le.mp (b i)).2

theorem supply [TileAPI R.k] [ChartedAPI R.k] [Good (pt R.k)] [PlateauAPI R] [RippleAPI.{0}]
    [NeZero X.O.level] {wt}
    (day : X.farm.Day S.dim) (high : S.Altitude X.O.level)
    (rate : RootRate X.r wt μ) (flow : X.M.deck.Flow θ)
    {skill : Skill R} [Service R skill]
    (emp : skill.Empowers (h.play X k) (X.fees C t))
    (leg : ∀ d a, C.Legible (X.M.post X.r t C d a)) :
    Keeper h k H wt := by
  obtain ⟨L,tile⟩ := day.tiled
  have base := day.airy.tileBase day.chart
  have pos := tile.positive base
  refine ⟨mint.toHonest,mint.dim,⟨_,pos⟩,k.regular X.nice (bound mint hp),
    fun d a x _ => RippleAPI.ballot.{0} (leg d a) x, ?_⟩
  intro d m hm
  let I := Finset.univ.filter (fun i => 0 < (H.row i).eval d)
  have mem (i) : i ∈ I ↔ 0 < (H.row i).eval d := by simp [I]
  obtain ⟨s,hg⟩ := mint.gather I
  obtain ⟨Z,cl,loc⟩ := cling h k d (mint.bounded hp hg d
    (fun i hi => le_of_not_gt (mt (mem i).mpr hi))) hm
  refine ⟨s,Z,loc,⟨L,day.tiled.positive_red base s.stable s.closed pos⟩,fun _ due =>
    hg.pull_weak (fun i hi => due i ((mem i).mp hi)), ?_⟩
  intro J hpJ
  have P := mint.patch hg
  have fair := Service.fair (skill := skill) (h.play X k) (X.fees C t) s Z (EPicR.pull s.map J)
    emp high (PlateauAPI.deck X.nice.toValid)
    P.selects cl (day.tiled.red base s.stable s.closed) hpJ S.dim
    (by rw [Nat.card_eq_fintype_card,S.card_rung])
  apply fair.openForSale
  rw [tab, ← Finset.sum_filter, mul_comm]
  exact P.toArea.taxi mint.dim flow rate J

end Wall.Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications

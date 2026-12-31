module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WellFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Runs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelPlumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Nozzle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Blob.Wet

/-!
# Mill: pricing a single stroke

Given an epoch formed with the ordinary geometric ledger.
Read the polarized vertical-charge cup in two ways:
* Minting: the full cap pays the receipt over all rows.
* Harvesting: at the supplied badge, the charge is the trace
  of a locally constant label-function, whose values are
  through-site bills along a comb.

The nozzle law computes these bills (sprinkler, integral scale).
Horizontal entries stretch by zero; charging entries stretch by
the relative vertical price. The product kills every mixed flash
with fewer than dimension-many charging entries. The all-charging
one is precisely the prescribed rank.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Space Lintel

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable {S : Shape R} {A : Ordnance S} {ν : A.D.Trace}
  {e : A.Epoch} {X : A.Rig} {b : Basin A.D S} {g : Badge S R.home}

structure Mill (e : A.Epoch) (ν : A.D.Trace) : Prop where
  forge : A.Forge
  belt : e.ledger = A.belt ν
  bal : A.D.Balanced ν

namespace Mill
variable (h : Mill e ν) (X : A.Rig)
include h

lemma minted : (e.seed X).Minted S.dim X.M.skiff.current (X.r.rate ν) := by
  change Farm.Crop.Minted (e.ledger.crop X) _ _ _
  rw [h.belt]
  exact h.forge.minted h.bal X

lemma over : LiesOver X.farm X.M.map (X.O.fdim S.dim) :=
  ⟨X.nice.layer, X.nice.charted,X.nice.proper,
    (h.forge.skiff X).param,(h.forge.skiff X).cart,(h.minted X).fertile.spdim⟩

lemma high : (1 : ℕ∞) ≤ X.O.level := by exact_mod_cast h.forge.high.trans_le X.high

end Mill

variable {d : VDivR X.farm.param}
namespace Blob
variable (r : Blob b X d)

def payout (ν : A.D.Trace) w (t : ℝ) k :=
  bounty (X.r.rate ν) X.farm (X.O.fdim S.dim) X.M.skiff.current
    r.dot (rays w (t • d) k)

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] in
lemma count {w c k} (hk : k ≤ S.dim) :
    (rays w (X := X) c k).length = S.dim := by
  simp [rays,Nat.sub_add_cancel hk]

variable (h : Mill e ν)
include h

lemma posts w t k (hk : k ≤ S.dim) :
    r.m * e.flash w d (t • d) k = A.depth * (r.payout ν w t k / S.dim.factorial) := by

  refine Eq.trans ?_ (congrArg (A.depth * ·)
    ((h.minted X).cap_all r.extends' (rays w (t • d) k) (count hk)))
  rw [Epoch.flash,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← r.eq,map_nsmul,nsmul_eq_mul]
  ring

variable [ChernAPI R.k] [PlumbLaw S]

variable (s : Sprinkler b g X d) [NeZero X.O.level]
include s

def slip (g : Badge S R.home) w (t : ℝ) k (i : A.D.Stone) q :=
  Receipt X.farm X.M.map X.M.skiff.current r.dot (rays w (t • d) k)
    (X.O.spIncl.app (X.r.lands g i)) (Comb.plumb (g.low X.O.level)) q

lemma ledger [HarvestAPI S] [Shape.RateAPI S] w t k (hk : k ≤ S.dim) :
    ∃ f : LocallyConstant A.D.Stone ℝ,
      r.payout ν w t k = ν f / R.wellVol b.y.stab ∧
      ∀ i, r.slip g w t k i (f i) := by
  have rated := Shape.RateAPI.orchard X.r X.nice.layer h.bal
  have len := count (w := w) (c := t • d) hk
  obtain ⟨f,p,-,slip⟩ := HarvestAPI.receipts rated (h.over X) (r.planted s)
    (fun _ => Comb.plumb_sound _ _) (fun _ => PlumbLaw.oriented _)
    (ls := rays w (t • d) k) (by rw [(h.minted X).fertile.port]; exact fun _ _ => True.intro)
    (by rw [len]) rfl X.M.skiff.current
  rw [Fintype.sum_unique] at p
  exact ⟨f (),by rw [← s.coast,g.coast_stab]; exact p,slip ()⟩

variable [RunsAPI R] [NozzleAPI S]

lemma read {w t k i q} (hk : k ≤ S.dim)
    (slip : r.slip g w t k i q) :
    (i ∉ A.D.plaques.extend b.U → q = 0) ∧
    (i ∈ A.D.plaques.extend b.U →
      q = (chords S (t/r.m) k).prod * ∏ j, (r.N j : ℝ)) := by
  obtain ⟨dry,wet⟩ := NozzleAPI.local_bill (h.over X)
    (c := Comb.plumb (g.low X.O.level))
    (OpenImm.of_isIso (CategoryTheory.CategoryStruct.id (Comb.plumb (g.low X.O.level)).X)) (PlumbLaw.oriented _)
    (r.planted s).vertical slip
  exact ⟨fun i => dry (r.dry s _ i),
    fun i => wet rfl (count hk) X.nice.iso (h.forge.skiff X).runs (r.wet s _ i)
      (r.stretches (h.over X) (h.high X) _ _ _ _)⟩

lemma photo [HarvestAPI S] [Shape.RateAPI S] {μ}
    (a : Setting.Trace.Amounts ν μ) (r : Blob b X d) :
    e.Shoots μ X b d := by
  intro w t k hk
  apply r.splash.photo μ t _ k hk
  obtain ⟨f,p,slip⟩ := r.ledger h s w t k hk
  have read i := r.read h s hk (slip i)
  rw [r.posts h w t k hk,p,a.rate r.splash.valid.large f _
    (fun i => (read i).1) (fun i => (read i).2)]

end Blob

public theorem photo [ChernAPI R.k] [PlumbLaw S] [RunsAPI R] [NozzleAPI S] [HarvestAPI S]
    [Shape.RateAPI S]
    (f : A.Forge) (belt : e.ledger = A.belt ν) (bal : A.D.Average ν)
    {μ} (a : Setting.Trace.Amounts ν μ) (t : A.Tuned) :
    (∀ U ∈ A.D.plaques.large, 0 ≤ μ U) ∧
    (∀ X, (e.seed X).Detailed) ∧
    e.FlashPass μ := by
  have h : Mill e ν := ⟨f,belt,bal.toBalanced⟩
  refine ⟨a.nn bal, fun X => (h.minted X).toDetailed,?_⟩
  intro X b d g v eff s
  obtain ⟨r⟩ := Blob.exists_blob (e.armed.policy.day X) t v eff
  have := f.nz X
  exact Blob.photo h s a r

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
open AG Lintel
open scoped Flume

public theorem finale [Flume] {R : Roster} (S : Shape R)
    [ChernAPI R.k] [PlumbLaw S] [RunsAPI R] [NozzleAPI S] [HarvestAPI S]
    [Shape.RateAPI S] [SourceAPI S] [NeckAPI S] [LandAPI S] [BodyAPI R]
    [CrownAPI S] [Crewed.RecastAPI S] [ChartDimAPI R.k] [GD.TileAPI R.k] [ScreenAPI R]
    {r : Reservoir} (h : wellspring.Fits r) :
    ∃ a : Aperture S, r.Ties a ∧
      ∀ ⦃U : Set (S.Panel → ℝ)⦄, IsCompact U → (∀ w ∈ U, S.ValidWidth w) →
        ∃ d : Depot S, d.Valid ∧ r.Shines a d U := by
  apply choir
  intro tun
  obtain ⟨a,W,v,s⟩ := SourceAPI.supply tun
  refine ⟨a,W,v, ?_⟩
  intro A t ν e ac μ m
  obtain ⟨p,src⟩ := s A t e
  obtain ⟨f,belt⟩ := h.takes ac
  obtain ⟨nn,d,h⟩ := Ordnance.photo f belt (h.average ac) m t
  exact ⟨nn,d,p,src.sells e h,src⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir

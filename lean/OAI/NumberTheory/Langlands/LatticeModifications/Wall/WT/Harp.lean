module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Waltz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Fountain

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG Space Mint Lamp Ordnance Lab

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Crossing R.p R.k R.n R.E] [ReelBase R] [ReelLegend R]
    {A : Ordnance S} {B : Ordnance r.dst} {F : r.Flame A}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    {E : A.Edition ρ}
    {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {a : ℕ} {q : Years r.dst a B.floor} {y : Years S a A.floor}

/-- One exchange year, both doors and the wall congruence, recording
the geometric options over the specified roll. -/
structure Harp (z : r.Hot) (F : r.Flame A) (peak : F.Meets dA dB E g f)
    (q : Years r.dst a B.floor) (y : Years S a A.floor)
    (roll : r.Roll A F.M (mate A B) y.val.l q.val.l) where
  drape : Drape F.M
  mi : F.min ≤ y.val.l
  bright : S.Bright y.val.l
  roof : (F.M.lug.node y.2.1 z.i roll.one_le Unit).Roof (q.2.1.node z.i Unit)
  digs : Digs (B := mate A B)
    (overStreet E F.toHeat y.2.1 z.i roll.one_le Unit) roll.arch roof
    (fun c d => c.g z.i = d.g z.i)
    (F.M.lug.view y.2.1 z.i roll.one_le Unit).f
    id dB (r.swingChord A B f)
    (fun x w => w.Reads 1 0 some x (R.keystone q.val.t))
  waltz : Waltz z A B dA dB E g f q.2.1 y.2.1
    (overPost E F.toHeat y.2.1 z.i roll.one_le Unit) roof
    (F.M.lug.view y.2.1 z.i roll.one_le Unit).roof

variable [EAPI R.k]
section
variable [LandAPI S] [ChartedAPI R.k] [Subsingleton R.I] [OverAPI R]
    [ReelWarm R] [R.Valid] [TwinAPI.{1} R] [CrossWall R] [GlowAPI R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R]

lemma harps (z : r.Hot) (ok : F.Ok) (peak : F.Meets dA dB E g f)
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (v : dA.Valid)
    (ex : r.Exact A.N) {roll : r.Roll A F.M (mate A B) y.val.l q.val.l}
    (fair : roll.Fair F)
    (mi : F.min ≤ y.val.l) (bl : S.Bright y.val.l)
    (et : y.val.t = q.val.t) (em : y.val.m = q.val.m)
    (gap : q.val.l < y.val.l) :
    Nonempty (Harp z F peak q y roll) := by
  have : Subsingleton r.Hot := ⟨fun _ _ => Shape.Rattle.Hot.ext (Subsingleton.elim ..)⟩
  obtain ⟨D,e⟩ := ok.unary z z.solo
  obtain ⟨p,d,t⟩ := CrossWall.wall z a0.body b0.body ex ok e peak
    q.2.1 y.2.1 et.symm em.symm gap y.2.2 mi fair
  refine ⟨D,mi,bl,p,d,?_,⟨d.rails.permits,?_⟩,⟨?_,le_rfl⟩,?_⟩
  · exact OverAPI.post a0.body peak.valid ok.valid.toValid peak.sends _ _ _ y.2.2 mi Unit
  · change R.keystone y.val.t ≤ _
    exact le_of_eq (congrArg R.keystone et)
  · exact (rise_walk a0.body v peak.sends peak.left roll.one_le mi).rails.permits
  · intro j e' x
    rw [Node.Map.pull_roof]
    exact twins a0 peak.valid ok.valid.toValid peak.sends D y.2.2 mi bl (t e' x j)

end

open Filter

variable [ChartedAPI R.k] [ReelWarm R] [R.Valid] [TwinAPI.{1} R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R]

lemma ballroom
    (land : ∀ S : Shape R, LandAPI S)
    (crown : ∀ S : Shape R, CrownAPI S)
    (over : ∀ [Subsingleton R.I], OverAPI R)
    (glow : ∀ [Subsingleton R.I], GlowAPI R)
    (cross : ∀ [Subsingleton R.I], CrossWall R) :
    Ballroom R guild := by
  intro S r z A B h ac a b m ex σ τ ρ _ _ _ dA dB v _ E g f peak _ q
  obtain ⟨F,ok,rfl⟩ := ac
  have := a.unary
  have := land S
  have := crown S
  have := over
  have := glow
  have := cross
  have pos : 0 < q.val.l := b.body.high.trans q.2.2
  filter_upwards [eventually_gt_atTop q.val.l, eventually_ge_atTop F.min,
    S.eventually_bright, ok.rolls m q.val.l pos]
  rintro n gap mi bl ⟨s,fair⟩ y et em rfl
  obtain ⟨p⟩ := harps (y := y) z ok peak a b v ex fair mi bl et em gap
  exact ⟨_,_,_,_,p.waltz⟩

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Kindling
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault

/-!
# Priming with slower wells

Use Radius at its speed w ≤ 1. The required fee has speed 1.
Compare on a common refinement, growing to the slower (wider)
wells there; the established paid box includes the required fee.
This allows the radius aperture to be taken **after** w.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}
namespace Day

open FieldSetup
variable {d : h.Day} {n : d.Bir} {X Y : d.D.Rig} {Q : Reserve}
  {m : Radial h} {C : ℝ} {w : h.shape.Depths} {ap : Aperture h.shape} {t : ℝ}

variable (hp : d.Piano n ap)
include hp

/-- Issue slower wells on high stages, using the basins at speed 1
for validity. -/
private lemma grow {g : X.Notes}
    (z : Plant n m (.const 1) C t g)
    (hw : Speed (h := h) w) :
    ∃ (Y : d.D.Rig), X ≤ Y ∧ ∃ g' : Y.Notes, Plant n m w C t g' := by
  obtain ⟨e,h,-⟩ := z
  have wells i : ∀ᶠ Y in atTop, ∃ f, n.tells Y f (m.basin w C i) := by
    have v := hp.valid (h i)
    refine hp.issues ⟨hw.native,hw.rat,v.cap_pos,v.cap_rat,v.large,v.fixed⟩ ?_
    intro j k
    exact le_trans (mul_le_mul_of_nonneg_left (hw.slow j k) v.cap_pos.le)
      (hp.mild (h i) j k)
  have : Nonempty d.D.Rig := ⟨X⟩
  have : IsDirectedOrder d.D.Rig := hp.directed
  obtain ⟨Y,r,g⟩ := ((eventually_ge_atTop X).and (eventually_all.mpr wells)).exists
  choose f k using g
  exact ⟨Y,r,_,f,k,rfl⟩

omit hp in
private lemma carry (r : X.Arrow Y) {hx : d.k.on X} (hy : d.k.on Y)
    {η : ℝ} (rest : d.L hx Q - η • d.H X ∈ X.farm.special.gd.weak) :
    d.L hy Q - η • d.H Y ∈ Y.farm.special.gd.weak := by
  have e : r.chime (d.L hx Q) = d.L hy Q := d.k.pull_price _ _ _ _
  have f : r.chime (d.H X) = d.H Y := d.k.epoch.armed.pull_hrz _ _
  rw [← e, ← f, ← map_smul, ← map_sub]
  exact r.weak rest

variable [Serre.Available.{0}] [HaveLocale]
    (tenor : d.Tenor) (pass : d.Passage n) (ord : h.g.Ordinary) (pace : d.Paced n)
include tenor pass ord pace

private lemma primed
    (radius : h.Radius) (flash : h.Flash Q)
    (clean : m.Clean) {η : ℝ} (p : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ C in 𝓝[>] (0:ℝ),
      ∀ {X : d.D.Rig} (hx : d.k.on X) {g : X.Notes},
        d.L hx Q - η • d.H X ∈ X.farm.special.gd.weak →
        Plant n m (.const 1) C t g →
        (d.ward hx Q).PaidUpThrough (h.tone Q) h.home g := by
  obtain ⟨w,hw,wins⟩ := radius Q flash m clean
  filter_upwards [eventually_mem_nhdsWithin,wins,
    Plant.feasible m ap hw.native p,Plant.feasible m ap (.const zero_lt_one) p] with t
    (ht : 0 < t) win cheap cheap'
  filter_upwards [win] with C gain
  intro X hx g rest z
  obtain ⟨Y,⟨r⟩,_,z'⟩ := grow hp z hw
  have hy := d.k.up hx ⟨r⟩
  have rest' := carry r hy rest
  have ready := z.fed hp clean ht.le p cheap' rest
  have moved := (z.pull hp r).fed hp clean ht.le p cheap' rest'
  have new := z'.fed hp clean ht.le p cheap rest'
  exact Fed.paid_of_slower hp tenor pass clean ord ready ht.le r moved pace hw.slow new gain

lemma kerosene (radius : h.Radius) : d.Kerosene n := by
  intro x flash a v B live r spaced
  let m : Radial h := ⟨a.r.length,a.r.coast,r⟩
  have clean : m.Clean := ⟨live.works.separate,spaced⟩
  have zero := live.hearth.ordinary ord
  obtain ⟨η,p,rest⟩ := live.hearth.fuel
  rw [zero,map_zero,sub_zero] at rest
  have tend : Tendsto (fun C => d.θ * C) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,eventually_mem_nhdsWithin.mono fun _ hc => mul_pos d.D.A.positive hc⟩
    simpa using ((show Continuous fun C => d.θ*C by fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [primed hp tenor pass ord pace radius flash clean p] with t go
  filter_upwards [tend.eventually go] with C bill
  intro Y k hy g wg
  rw [zero,map_zero,zero_add]
  obtain ⟨e,h,rfl⟩ := wg.tells
  exact bill hy (carry k hy rest) ⟨e,h,Finset.smul_sum⟩

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce

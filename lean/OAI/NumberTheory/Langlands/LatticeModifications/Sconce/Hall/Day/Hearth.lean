module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Tenor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault
import OAI.NumberTheory.Langlands.AG.Parameter.Gauge

/-!
# Thermal reserve

The Blaze's retained fraction supplies any sufficiently small horizontal
parts at the expense of a tiny positive vertical fee. For ordinary
chambers we use no such fee.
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

open LinearAlgebra.Langlands

variable (d : h.Day) {X : d.D.Rig} (hx : d.k.on X)

abbrev L (hx : d.k.on X) (P : Reserve) : X.Chord := d.k.price X hx (h.pig P)
abbrev H (X : d.D.Rig) := X.farm.hrz (h.g.shape h.g.base).principal

structure Hearth (hx : d.k.on X) (Q : Reserve) (M : X.Chord) (e : X.Notes) (B : ℝ) : Prop
    extends Thermal (d.L hx Q) e M (d.H X) where
  tiny (z : X.Fingers) : d.D.A.depth * z.eval e ≤ B
  ordinary : h.g.Ordinary → e = 0

lemma pure (ord : h.g.Ordinary) (y) :
    d.k.price X hx y = X.farm.hrz (h.g.width h.g.base (h.g.sumPair y)) := by
  rw [Crown.price, Rise.Dye.price_def,(d.k.valid X hx).zero ord]; simp

private lemma spare {Q} (bright : h.g.Bright (h.pig Q)) (ord : h.g.Ordinary) (w) :
    ∃ η : ℝ, 0 < η ∧ d.L hx Q - η • X.farm.hrz w ∈ X.farm.special.gd.weak := by
  obtain ⟨s,g⟩ := bright.carve ((h.g.width h.g.base).symm w)
  obtain ⟨η,(hη : 0 < η),b⟩ := ((eventually_mem_nhdsWithin.and
    (g.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))))).exists
  refine ⟨η,hη,?_⟩
  have m := d.k.weak_price X hx b
  rw [map_sub,map_smul,d.pure hx ord (h.g.strip s _), Rise.sumPair_strip, LinearEquiv.apply_symm_apply] at m
  exact m

include hx in
private lemma bdd (e : X.Notes) : ∃ c : ℝ, ∀ z : X.Fingers, z.eval e ≤ c := by
  have hDay : X.farm.Day _ := d.k.policy.day ⟨X,hx⟩
  obtain ⟨c,hc⟩ := hDay.rows.some.bounded_gauges 1 e
  exact ⟨c,fun z => by simpa using hc _ (z.gauge hDay.good.toRegular zero_le_one)⟩

lemma hearth {Q} (flash : h.Flash Q) {M : X.Chord}
    (hm : M ∈ LinearMap.range (d.k.price X hx))
    {B : ℝ} (hp : 0 < B) :
    ∃ e, d.Hearth hx Q M e B := by
  have g : h.g.Bright (h.pig Q) := h.G.bright_fresco h.G.views h.valid flash.live
  have w := d.k.weak_price X hx g
  by_cases ho : h.g.Ordinary
  · obtain ⟨y,rfl⟩ := hm
    rw [d.pure hx ho]
    refine ⟨0, ⟨fun _ => by simp, ?_, ?_, ?_⟩, fun _ => by simpa using hp.le, fun _ => rfl⟩
    · simpa using w
    · simpa using d.spare hx g ho (h.g.width h.g.base (h.g.sumPair y))
    · simpa using d.spare hx g ho (h.g.shape h.g.base).principal

  obtain ⟨e,h⟩ := d.k.access X hx g
  obtain ⟨c,hc⟩ := d.bdd hx (-e)
  let e' := e + c • VDivR.scalar _
  obtain ⟨b,hb⟩ := d.bdd hx e'
  obtain ⟨t,ht,ht1,htb⟩ :
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ d.D.A.depth * (t*b) < B := by
    have cf : Continuous fun t => d.D.A.depth * (t*b) := by fun_prop
    have := (gt_mem_nhds (α := ℝ) zero_lt_one).and
      ((cf.tendsto 0).eventually (gt_mem_nhds (by simpa using hp)))
    exact (eventually_mem_nhdsWithin.and
      (this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))).exists

  have hot : d.L hx Q - X.farm.cl (t • e') ∈ X.farm.special.gd.positive := by
    have eq : d.L hx Q - X.farm.cl (t • e') =
        t • (d.L hx Q - X.farm.cl e) + (1-t) • d.L hx Q := by
      unfold e'
      rw [map_smul,map_add,map_smul, Farm.cl_scalar, smul_zero, add_zero,
        sub_smul, one_smul, smul_sub]
      abel
    rw [eq]
    exact PointedCone.add_mem_algInterior (X.farm.special.gd.positive.smul_mem ht h)
      (X.farm.special.gd.weak.smul_mem (sub_nonneg.mpr ht1.le) w)
  have fuel y : ∃ η : ℝ, 0 < η ∧
      d.L hx Q - X.farm.cl (t • e') - η • y ∈ X.farm.special.gd.weak := by
    simpa only [smul_neg, ← sub_eq_add_neg] using
      PointedCone.mem_algInterior_iff.mp hot (-y)
  refine ⟨_, ⟨?_,GD.positive_weak hot,fuel _,fuel _⟩, ?_, fun ord => (ho ord).elim⟩
  · intro z
    simp only [e',map_smul, map_add, Parameter.Touch.eval_scalar,smul_eq_mul,mul_one]
    exact mul_nonneg ht.le (neg_le_iff_add_nonneg'.mp (by simpa using hc z))
  · intro z; rw [map_smul,smul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb z) ht.le) d.D.A.positive.le) htb.le

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce

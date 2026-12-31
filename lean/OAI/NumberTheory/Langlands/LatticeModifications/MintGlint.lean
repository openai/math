module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.PieWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Glint by a marking window

Gauging an actual pair lets us use weather at bounded labels.
Omit actual archimedean offsets when putting plates, since offset
movements are already tiny.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace FieldSetup

open Filter _root_.Topology Scope Scope.Quake MGL
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F]

def MildMove (S : FieldSetup F) (ε : ℝ) (g : Offset S.n F) : Prop :=
  ∀ b, ‖((S.move b g)⁻¹).val - 1‖ < ε

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}

lemma mildMove (k : S.OkLie) {ε} (he : 0 < ε) : ∀ᶠ g in 𝓝 1, MildMove S ε g := by
  refine eventually_all.mpr fun b => ?_
  have h : Continuous (S.move b) := by
    cases b
    · exact k.embedding.continuous
    · exact continuous_const
  have cc : Continuous fun x => ‖((S.move b x)⁻¹).val - 1‖ :=
    ((Units.continuous_val.comp h.inv).sub continuous_const).norm
  exact (cc.tendsto 1).eventually (gt_mem_nhds (by simpa using he))

lemma MildMove.shines (k : l.Kinematics) (d : l.Detection) {g ε} (hg : S.MildMove ε g)
    (x : q.Pair) {w : l.Window} (hw : w.1 = 1)
    {r t t'} (h : Ordered p q.shape r t) (ht : dist t t' < ε)
    (s u v b j) :
    ((x.window w).site r).plate.Shines s u ε t' v b j
      (((x.site r).offset g).path (S.dial t v) b j) := by
  let f := x.site r
  let c := S.dial t v
  refine ⟨k.sane (f.offset g).realized (k.sorted (subset_closure h) v).toReady _ _,
    t, (S.move b g)⁻¹, ?_, ht, hg b⟩
  have hd := d.window f w c b j
  rw [hw,map_one,inv_one] at hd
  have he := hd.symm.trans (k.offset f g c b j)
  rw [inv_one,mul_one] at he
  exact he _

end FieldSetup

namespace Station

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}


structure Glints (r : Station I l y) (A : Badges) (i : I) (ε : ℝ) : Prop where
  ordered (b : Badge) : b ∈ A →
    Ordered p (y b.slot) ((r.s i).side b.col) ((r.s i).color b.col)
  side (b : Badge) : b ∈ A → (r.s i).side b.col = r.s0.side b.col
  color (b : Badge) : b ∈ A → dist ((r.s i).color b.col) (r.s0.color b.col) < ε
  move (b : Badge) : b ∈ A →
    ∀ g ∈ (S.chartAt (r.x b).style).cube ((r.x b).side (r.micro i b)), S.MildMove ε g

lemma Valid.glints {r : Station I l y} {A} (h : r.Valid U A)
    (k : S.OkLie) {ε} (he : 0 < ε) : ∀ᶠ i in U.f, r.Glints A i ε := by
  filter_upwards [h.keeps_strict,
    eventually_all.mpr (fun b : A => h.s.side b b.2),
    eventually_all.mpr (fun b : A => Metric.tendsto_nhds.mp (h.s.color b b.2) _ he),
    eventually_all.mpr (fun b : A =>
      ((h.flight.big b b.2).side_small (r.x b)).mono_right nhdsWithin_le_nhds |>.eventually
      ((k.chartAt_ok (r.x b).style).near_cube (mildMove k he)))] with i hi hs hc hm
  exact ⟨hi,fun _ hb => hs ⟨_,hb⟩,fun _ hb => hc ⟨_,hb⟩,fun _ hb => hm ⟨_,hb⟩⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications


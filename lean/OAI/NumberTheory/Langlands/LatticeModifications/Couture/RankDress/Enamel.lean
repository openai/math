module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.VitrineRank
public import OAI.NumberTheory.Langlands.ModelProperties
public import OAI.NumberTheory.Langlands.MorMetric
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Amplifier.ReplicaAmp
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Single rank viewer over an attained system: passive completeness
and exact empty supports.

This is completeness **before** the filtered union of slots;
in particular the solves-style convention is split with designated
coefficients (complete at each fixed chart, split after amplifying by more
slots), not claiming the filtered union complete at this raw stage.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac
open ArithmeticShtukas.Vitrine WireSys

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
    {S : WireSys K} {M : PackOn B K} (d : RankDress S M)
    [S.Attained]

theorem whole : LengthComplete d.m.cat := by infer_instance

theorem passive_arrows (X Y : d.m.cat) : CompleteSpace (Mor X Y) := by infer_instance

variable [Reamp.{0}]

theorem empty
    {X : d.armor.B.N} {x : (d.armor.port ()).sys.pred X}
    (hx : (d.armor.ctrl ()).Supports ⊥ x) :
    ∃ y, d.glass.amp.base y = x := by
  obtain ⟨m,n,h,hm,hn⟩ := Storage.exists_apart hx hx disjoint_bot_left
  obtain ⟨X,rfl⟩ := d.expand_bijective.surjective X
  obtain ⟨p,hp⟩ := d.direct_dances.descend d.direct_full h (X := X) x
  rw [hm, hn, dist_self] at hp
  refine ⟨d.plateCut p, ?_⟩
  rw [← d.on_base]
  exact (dist_le_zero.mp hp).symm

/-- On any fixed chart, the displayed cut range with rank metric in the
viewer is complete. -/
theorem cuts_complete (i) (X : K) :
    IsComplete (Set.range (d.direct.close (X := X) i)) :=
  (completeSpace_iff_isComplete_range
    (isometry_iff_dist_eq.mpr (d.direct.dist_close (X := X) i)).isUniformInducing).mp
      inferInstance

/-- Likewise the allowed coefficients on that chart between any wires. -/
theorem arrows_complete (i) (X Y : d.armor.B.N) :
    IsComplete (Set.range (d.glass.amp.spin (X := X) (Y := Y) i)) := by
  refine (completeSpace_iff_isComplete_range (Isometry.isUniformInducing ?_)).mp inferInstance
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [Mor.dist_eq, Mor.dist_eq]
  have h := d.glass.amp.spin_rk (X := X) (Y := Y) i (x - y)
  have e : d.glass.amp.spin i x - d.glass.amp.spin i y = d.glass.amp.spin i (x - y) := by
    refine sub_eq_iff_eq_add.mpr ?_
    rw [← d.glass.amp.spin_add, sub_add_cancel]
  rw [e]
  rw [d.armor.w, show d.plate.W = 1 from rfl, div_one, div_one] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

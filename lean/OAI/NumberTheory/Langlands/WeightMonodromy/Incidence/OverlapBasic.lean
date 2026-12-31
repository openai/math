module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.LinkWeights

/-!
# Overlap weights and refinement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

namespace Seg

variable {I J K I' J' : Seg} {s : ℝ}

@[simp] theorem mem_inter : s ∈ I.inter J ↔ s ∈ I ∧ s ∈ J := by
  simp only [mem, inter, max_le_iff, lt_min_iff]
  exact and_and_and_comm

theorem le_inter : K ≤ I.inter J ↔ K ≤ I ∧ K ≤ J := by
  simp only [le, inter, max_le_iff, le_min_iff]
  exact and_and_and_comm

theorem inter_le_left : I.inter J ≤ I := (le_inter.mp le_rfl).1
theorem inter_le_right : I.inter J ≤ J := (le_inter.mp le_rfl).2

theorem inter_eq_left (h : I ≤ J) : I.inter J = I :=
  le_antisymm inter_le_left (le_inter.mpr ⟨le_rfl, h⟩)

theorem inter_eq_right (h : J ≤ I) : I.inter J = J :=
  le_antisymm inter_le_right (le_inter.mpr ⟨h, le_rfl⟩)

theorem inter_mono (h : I ≤ I') (g : J ≤ J') : I.inter J ≤ I'.inter J' :=
  le_inter.mpr ⟨inter_le_left.trans h, inter_le_right.trans g⟩

theorem inter_pos : (I.inter J).Pos ↔ I.Hit J :=
  ⟨fun h => ⟨_, mem_inter.mp h.lo_mem⟩, fun ⟨_, g⟩ => pos_of_mem (mem_inter.mpr g)⟩

end Seg

namespace Route

open Finset Function

variable {V L ι κ : Type*}

/-- Geometric overlap in the low segment. -/
def zone (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ)
    (z : Q.Vert) (h : U.Vert) (v : V) : Seg :=
  (Q.seg z).inter ((U.seg h).shift (P.logP v))

variable {P : Route V L} {Q : Meshed L ι} {U : Meshed L κ}
variable {z : Q.Vert} {h : U.Vert} {v : V}

theorem mem_zone {s : ℝ} :
    s ∈ P.zone Q U z h v ↔ s ∈ Q.seg z ∧ s - P.logP v ∈ U.seg h := by
  rw [zone, Seg.mem_inter, Seg.mem_shift]

theorem Overlap.pos (a : P.Overlap Q U z h v) : (P.zone Q U z h v).Pos :=
  Seg.inter_pos.mpr a.hit

theorem Overlap.portion_rate (a : P.Overlap Q U z h v) :
    P.overlapPortion Q U z h v =
      (P.zone Q U z h v).cost * P.rate Q.toSide U.toSide v := by
  simp only [overlapPortion, ite_eq_left a, zone, rate]
  ring

theorem overlapPortion_zero (a : ¬ P.Overlap Q U z h v) :
    P.overlapPortion Q U z h v = 0 :=
  ite_eq_right a

theorem exists_overlap [Fintype V] (a : P.overlapWeight Q U z h ≠ 0) :
    ∃ v, P.Overlap Q U z h v :=
  of_not_not fun b => a (sum_eq_zero fun v _ => overlapPortion_zero fun c => b ⟨v, c⟩)

theorem Link.zone (a : P.Link Q U z h v) : P.zone Q U z h v = Q.seg z :=
  Seg.inter_eq_left a.inside

theorem LowCut.overlapPortion (cut : P.LowCut Q U) (hq : Q.Good) :
    P.overlapPortion Q U = P.portion Q U := by
  funext z h v
  by_cases a : P.Overlap Q U z h v
  · rw [a.portion_rate, (a.link cut).portion_rate, (a.link cut).zone]
  · rw [overlapPortion_zero a, portion_zero fun b => a (b.overlap hq)]

theorem LowCut.overlapWeight [Fintype V] (cut : P.LowCut Q U) (hq : Q.Good) :
    P.overlapWeight Q U = P.weight Q U := by
  unfold Route.overlapWeight weight
  rw [cut.overlapPortion hq]

variable {ι' κ' : Type*} {Q' : Meshed L ι'} {U' : Meshed L κ'}
variable {p : Q.Vert → Q'.Vert} {q : U.Vert → U'.Vert}

theorem Overlap.coarsen (a : P.Overlap Q U z h v)
    (hp : Q.Refines Q' p) (hq : U.Refines U' q) :
    P.Overlap Q' U' (p z) (q h) v where
  active := a.active
  label := by rw [← hp.label, ← hq.label, a.label]
  hit := a.hit.mono (hp.le _) (Seg.shift_le_shift.mpr (hq.le _))

private theorem cost_partition
    (hp : Q.Refines Q' p) (hq : U.Refines U' q) {z' h'}
    (a : P.Overlap Q' U' z' h' v)
    (t : Finset (Q.Vert × U.Vert))
    (ht : ∀ z h, (z, h) ∈ t ↔ p z = z' ∧ q h = h' ∧ P.Overlap Q U z h v) :
    ∑ e ∈ t, (P.zone Q U e.1 e.2 v).cost = (P.zone Q' U' z' h' v).cost := by
  refine (Seg.sum_increments Real.exp_monotone a.pos t
    (fun e => P.zone Q U e.1 e.2 v) ?_ ?_ ?_).2 ?_
  · rintro ⟨z, h⟩ he
    exact ((ht _ _).mp he).2.2.pos
  · rintro ⟨z, h⟩ he
    obtain ⟨rfl, rfl, _⟩ := (ht _ _).mp he
    exact Seg.inter_mono (hp.le _) (Seg.shift_le_shift.mpr (hq.le _))
  · rintro ⟨z, h⟩ he ⟨Z, H⟩ hE ⟨s, hs, hs'⟩
    obtain ⟨hz, hh, _⟩ := (ht _ _).mp he
    obtain ⟨hZ, hH, _⟩ := (ht _ _).mp hE
    obtain ⟨hsz, hsh⟩ := mem_zone.mp hs
    obtain ⟨hsZ, hsH⟩ := mem_zone.mp hs'
    have l : Q.label z = Q.label Z := by rw [hp.label z, hz, hp.label Z, hZ]
    have m : U.label h = U.label H := by rw [hq.label h, hh, hq.label H, hH]
    exact Prod.ext (hp.good.unique ⟨_, hsz, hsZ⟩ l) (hq.good.unique ⟨_, hsh, hsH⟩ m)
  · intro s hs
    obtain ⟨z, rfl, hz⟩ := hp.cover (mem_zone.mp hs).1
    obtain ⟨h, rfl, hh⟩ := hq.cover (mem_zone.mp hs).2
    refine ⟨(z, h), (ht _ _).mpr ⟨rfl, rfl, ?_⟩, mem_zone.mpr ⟨hz, hh⟩⟩
    exact ⟨a.active, by rw [hp.label, hq.label, a.label], s, hz, Seg.mem_shift.mpr hh⟩

variable [Fintype ι] [Fintype κ]

theorem group_overlapPortion (P : Route V L)
    (hp : Q.Refines Q' p) (hq : U.Refines U' q) (v : V) (z' h') :
    groupSum (Prod.map p q) (fun e => P.overlapPortion Q U e.1 e.2 v) (z', h') =
      P.overlapPortion Q' U' z' h' v := by
  classical
  let s : Finset (Q.Vert × U.Vert) := {e | Prod.map p q e = (z', h')}
  rw [groupSum_apply]
  by_cases a : P.Overlap Q' U' z' h' v
  · let t := s.filter fun e => P.Overlap Q U e.1 e.2 v
    have hc := cost_partition hp hq a t (by
      intros
      simp only [t, s, mem_filter, mem_univ, Prod.map_apply, Prod.mk.injEq, true_and, and_assoc])
    conv_rhs => rw [a.portion_rate, ← hc, ← hp.side, ← hq.side, sum_mul]
    rw [← sum_subset (show t ⊆ s from filter_subset ..)]
    · exact sum_congr rfl fun e he => (mem_filter.mp he).2.portion_rate
    · intro e he h
      exact overlapPortion_zero fun b => h (mem_filter.mpr ⟨he, b⟩)
  · rw [overlapPortion_zero a]
    refine sum_eq_zero ?_
    rintro ⟨z, h⟩ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.mp he).2
    exact overlapPortion_zero fun b => a (b.coarsen hp hq)

theorem group_overlapWeight [Fintype V] (P : Route V L)
    (hp : Q.Refines Q' p) (hq : U.Refines U' q) :
    groupSum (Prod.map p q) (uncurry (P.overlapWeight Q U)) =
      uncurry (P.overlapWeight Q' U') := by
  apply funext
  rintro ⟨z', h'⟩
  unfold groupSum uncurry overlapWeight
  rw [sum_comm]
  exact sum_congr rfl fun v _ => P.group_overlapPortion hp hq v z' h'

end Route
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

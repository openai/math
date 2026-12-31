module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Radices and restriction as arrows at both sorts of port
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

variable {u u' v v' : ℝ} {p q : Nat.Primes} {f : Profile G} {port' : Port L}

namespace Port

open CategoryTheory.Langlands

variable (h : t.Valid)
include h

theorem rad_self (hu : port.Valid u) (hp : p ∈ t.uses) :
    port.rad t p u u = aid _ := by
  cases port
  · exact h.radT_self hp hu
  · exact h.radS_self _ _ hp

theorem rad_trans (hu : port.Valid u) (hp : p ∈ t.uses) (hu' : u ≤ u') (hv : u' ≤ v) :
    port.rad t p u u' ≫ₐ port.rad t p u' v = port.rad t p u v := by
  cases port
  · exact h.radT_trans hp hu hu' hv
  · exact h.radS_trans _ hp hu' hv

theorem rad_comm (hu : port.Valid u) (hp : p ∈ t.uses) (hq : q ∈ t.uses)
    (hu' : u ≤ u') (hv : u ≤ v) (he : u' - u = v' - v) :
    port.rad t p u u' ≫ₐ port.rad t q u' v' = port.rad t q u v ≫ₐ port.rad t p v v' := by
  cases port
  · exact h.radT_comm hp hq hu hu' hv he
  · exact h.radS_comm _ hp hq hu' hv he

theorem rad_res (hu : port.Valid u) (hp : p ∈ t.uses) (hle : port' ≤ port) (hv : u ≤ v) :
    port.rad t p u v ≫ₐ port.res port' t v = port.res port' t u ≫ₐ port'.rad t p u v := by
  cases port <;> cases port'
  · simp [res]
  · exact h.radT_ev _ hp hu hv
  · cases hle
  · exact h.radS_res hp hle hv

theorem ev_res (hu : 0 ≤ u) (hle : port' ≤ port) :
    port.ev t u ≫ₐ port.res port' t u = port'.ev t u := by
  cases port <;> cases port'
  · simp [ev,res]
  · simp [ev,res,S]
  · cases hle
  · exact h.ev_res hle hu

theorem radG_self (hu : port.Valid u) (hp : p ∈ t.uses) :
    port.radG t p u u = aid _ := by
  unfold radG
  rw [rad_self h hu hp, Bundle.map_aid]

theorem radG_trans (hu : port.Valid u) (hp : p ∈ t.uses) (hu' : u ≤ u') (hv : u' ≤ v) :
    port.radG t p u u' ≫ₐ port.radG t p u' v = port.radG t p u v := by
  unfold radG
  rw [Bundle.map_seq_map, rad_trans h hu hp hu' hv]

theorem radG_comm (hu : port.Valid u) (hp : p ∈ t.uses) (hq : q ∈ t.uses)
    (hu' : u ≤ u') (hv : u ≤ v) (he : u' - u = v' - v) :
    port.radG t p u u' ≫ₐ port.radG t q u' v' = port.radG t q u v ≫ₐ port.radG t p v v' := by
  unfold radG
  rw [Bundle.map_seq_map, Bundle.map_seq_map, rad_comm h hu hp hq hu' hv he]

theorem radG_res (hu : port.Valid u) (hp : p ∈ t.uses) (hle : port' ≤ port) (hv : u ≤ v) :
    port.radG t p u v ≫ₐ port.resG port' t v = port.resG port' t u ≫ₐ port'.radG t p u v := by
  unfold radG resG
  rw [Bundle.map_seq_map, Bundle.map_seq_map, rad_res h hu hp hle hv]

theorem evG_res (hu : 0 ≤ u) (hle : port' ≤ port) :
    port.evG t u ≫ₐ port.resG port' t u = port'.evG t u := by
  unfold evG resG
  rw [Bundle.map_seq_map, ev_res h hu hle]

theorem radG_ev (hu : 0 ≤ u) (hp : p ∈ t.uses) (hv : u ≤ v) (port : Port L) :
    t.radTG p u v ≫ₐ port.evG t v = port.evG t u ≫ₐ port.radG t p u v :=
  radG_res h (port := .tape) hu hp port.le_tape hv

omit h in
theorem evG_tape (t : Tape P L) (u : ℝ) : Port.tape.evG t u = aid (t.T u).gen :=
  Bundle.map_aid (t.T u)

theorem evD [Coherent R] (hl : l.Valid) (hu : 0 ≤ u) (hf : port.Fits u f) (C : R.Bundle) :
    (C.gen ◁ₐ port.evG t u).pull (port.D l u f C) =
      (tLeft C.gen).sub (l.kernel u f) := by
  suffices (port.evG t u).pull (port.F l u f) = l.kernel u f by
    rw [← this, (tLeft_exact _).sub_pull]; rfl
  cases port
  · rw [evG_tape, Mor.aid_pull]; rfl
  · exact (hl.kernel_fit h hu hf).symm

end Port

namespace PacketLaws

theorem radD (h : PacketLaws l) (hf : port.Fits u f) (hp : p ∈ t.uses) (hle : u ≤ v)
    (C : R.Bundle) :
    (C.gen ◁ₐ port.radG t p u v).QuotIso (port.D l u f C) (port.D l v f C) :=
  (h.rad hf hp hle).map (tLeft_rightExact C.gen)

theorem resD (h : PacketLaws l) (hf : port.Fits u f) (hle : port' ≤ port)
    (hf' : port'.Fits u f) (C : R.Bundle) :
    (C.gen ◁ₐ port.resG port' t u).QuotIso (port.D l u f C) (port'.D l u f C) :=
  (h.res hf hle hf').map (tLeft_rightExact C.gen)

end PacketLaws
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet

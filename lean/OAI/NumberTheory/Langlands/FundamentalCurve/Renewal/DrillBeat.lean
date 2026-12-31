module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Drill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Ballroom
public import OAI.NumberTheory.Langlands.Beat
import OAI.NumberTheory.Langlands.EchoIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap

/-! # Drilling with drift produces a beat -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith Filter Topology

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {s : Scalar R} {c : Bool}
variable {d : Type} [Fintype d]
local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c
variable {I : Type} {l : Filter I}

namespace Ballroom

variable (h : Ballroom m s c)
include h

variable {X : I → (m.horiz c).R.Bundle} {r : ℝ}

theorem peaks_realize (k : Peaks l X (fun _ => r)) :
    Peaks l (fun i => (H).realize.bundle (X i)) (fun _ => r) :=
  ⟨k.rank.congr (fun _ => ((H).realize.rank_eq _).symm),
   k.dAbs.congr (fun _ => (h.strong.dAbs _ _).symm)⟩

theorem peaks_translate (k : Peaks l X (fun _ => r))
    {z : I → TimeGroup G} {t} (hz : Tendsto z l (𝓝 t)) :
    Peaks l (fun i => (tr (z i)).bundle (X i)) (fun _ => t.scale * r) := by
  let := h.compatible
  have hs := (TimeGroup.continuous_scale.tendsto t).comp hz
  refine Peaks.change (x := fun i => (z i).scale * r) ⟨?_, ?_⟩ ?_
  · exact k.rank.congr fun i => ((h.translate (z i)).rank (X i)).symm
  · have a := hs.mul k.dAbs
    rw [mul_zero] at a
    exact a.congr fun _ => (h.dAbs ..).symm
  · simpa using (hs.mul_const r).sub_const (t.scale * r)

theorem realize_echo
    (q : I → TimeGroup G) (A : I → Diagram d (H).R.B) (u : (d → ℂ) → V)
    (r : Width d → ℝ)
    (ha : ∀ i, (σ).Horizontal (A i))
    (hp : ∀ W, Peaks (R := (H).R) l (fun i => A i W) (fun _ => r W))
    (ht : ∀ x, Tendsto (fun i => (V).ρ (q i) (mark (A i) x)) l (𝓝 (u x))) :
    Echo l s (fun i => encoder m s c (q i))
      (fun i => (A i).post (H).realize.bundleAF) u r where
  horizontal i := h.realize.horiz (ha i)
  peaks W := h.peaks_realize (hp W)
  tracks x :=
    ⟨_, ht x, fun i => by
      rw [encoder_ρ]
      exact (m.D.sub.coe_hvec s c (ha i) x).symm⟩

end Ballroom

variable [Division.Laws] [PencilExtension.{0}] [IsTopologicalGroup G]
variable {v : (d → ℂ) →ₗ[ℂ] (m.heightRep s c)}
variable {q : I → TimeGroup G}
variable {A : I → Diagram d (m.horiz c).R.B}

theorem Drill.beat (k : Drill l m s c v q A) (h : Ballroom m s c) (w : Place R) :
    Beat l s V (fun i => encoder m s c (q i)) v (drillRaise v A w) := by
  let := h.coherent
  refine ⟨rfl, ?_, ?_⟩
  · exact ⟨_, funext (fun i => (A i).post_graph _),
      (h.realize_echo q A v _ k.horizontal k.peaks k.marks).of_iso h.valid
        (fun i => (m.D.iso_twist_zero c w (A i)).symm)⟩
  · intro z t hz
    refine ⟨_, funext (fun i => (A i).post_graph _), ?_⟩
    refine Echo.of_iso ?_ h.valid (fun i => (m.D.iso_moved_zero c w (A i) (z i)).symm)
    refine h.realize_echo _ _ _ _ (fun i => (h.translate _).horiz (k.horizontal i))
      (fun W => h.peaks_translate (k.peaks W) hz) ?_
    intro x
    apply ((m.unitary_heightRep s c).tendsto_ride hz (k.marks x)).congr
    intro i
    rw [h.ride (k.horizontal i), (V).ride_ρ (k.central i _)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

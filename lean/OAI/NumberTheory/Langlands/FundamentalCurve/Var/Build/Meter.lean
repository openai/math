module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Kernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Meet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Gauge


/-!
# Meter soundness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

lemma realize (q : T.M.Rect A.pos Unit) (E : World R clock) (pos : 0 < len _ E) :
    ∃ x : Plug (palette T) A, (meter T).spread x.stamp = true ∧
      (meter T).query x = q ∧ (meter T).bonus x.stamp = len _ E ∧
      Meter.Attached (scene T) x.stamp E := by
  choose p tip static _ using fun j ↦ gauge (T := T) true (q j ()) zero_lt_one 0
  let c := mintSpread p
  obtain ⟨s,_⟩ := c.create (fun _ ↦ rfl) (Chip.full_many (c := c) rfl rfl)
  let x : Stamp T := {
    src := A
    pin := Socket.pad ⟨c,s⟩ E
    pos := mul_pos zero_lt_one pos
    many := fun _ ↦ ⟨rfl,static⟩
    indiv := fun h ↦ Bool.noConfusion h }
  refine ⟨⟨x,.refl _⟩,rfl,(query_refl x).trans ?_,one_mul _,s.pay,.refl _,?_⟩
  · ext j k : 1; exact tip j
  · intro m f
    change ∃ U, (aid m.amb ⊗ₐ aid _).push _ = _
    rw [tMap_aid, Mor.aid_push, link]
    exact ⟨_, (deck m).pad_right s.board E _⟩

lemma meter_sound (T : System t) : (meter T).Sound (scene T) where
  laws := T.laws
  scene := scene_sound T
  meet := scene_meet T
  bonus x := x.pos
  isSpread {x} h := by
    refine ⟨?_,Stamp.abundant h,(x.many h).2⟩
    change (x.chip.k - 1) / T.a = 0
    rw [x.chip.unit h, sub_self, zero_div]
  split := Stamp.split
  individual {x} h := (x.indiv h).1
  window := Stamp.window
  nested h := Stamp.nested h
  realize := realize
  rank := rank_scene
  kernel s r _ := kernel _ _ _ r s

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

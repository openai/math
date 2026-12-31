module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GridRack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Craft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compact

/-!
# Square bench grid and seed
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Context Wires.Denoms

@[expose] public section

lemma yPose_covers {G : Type} [Group G] (p : Fin 2 → G) :
    p = fun i => ![p 0 / p 1, 1] i * p 1 := by
  funext i
  fin_cases i
  · exact (div_mul_cancel ..).symm
  · exact (one_mul _).symm

def yGrid (G : Ground) : RayGrid G (free _ 2) G.Z where
  pose x := ![x,1]
  covers p := ⟨_,_,yPose_covers p⟩
  normal := ⟨coord _ (1 : Fin 2), fun _ => one_mul _⟩

variable [L.BenchKit] [L.Running]
open scoped BenchKit

abbrev yBack (L : T.Level) [L.BenchKit] [L.Running] := gridBack L.denoms (yGrid _)

abbrev yRack (H : Harmonic L.ground.K) (S : Set L.Z) : L.Rack H 2 L.Z ↑(Sᶜ) :=
  gridRack (yGrid _) H Subtype.val

lemma Spool.Crafted.back {X : L.Spool} {x : Op L.Z X}
    (h : X.Crafted X (fun z => KEnd.hom (x z))) :
    x ∈ L.yBack.alg X :=
  let ⟨_,a,e⟩ := h
  (mem_gridBack ..).mpr ⟨_,a,e⟩


variable {H : Harmonic L.ground.K}

theorem seed_yRack [L.arena.Rich] [L.wires.Compactifies] {S : Set L.Z} (hc : IsCompact S) :
    (yRack (L := L) H S).Seeded := by
  apply seed_grid
  intro X a b ha hb he
  funext x
  have h : L.wires.score.Covariant (a-b) := by
    rw [sub_eq_add_neg]
    exact (ha.add hb.neg).covariant
  apply sub_eq_zero.mp
  refine h.zero_of_compact hc 1 1 (show (0 : Fin 2) ≠ 1 by decide) (fun p hp => ?_) x
  simp only [one_mul] at hp
  change a p - b p = 0
  rw [yPose_covers p, ha.covariant.equivariant, hb.covariant.equivariant]
  exact sub_eq_zero.mpr (congrArg _ (he ⟨_,hp⟩))

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

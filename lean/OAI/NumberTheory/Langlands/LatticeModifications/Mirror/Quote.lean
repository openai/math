module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press

import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Loom.Rain
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.DyePrice
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Mirror theorem

Embedding in the stepped window reveals price drop via two mechanisms:
wet (Gauss specialization) prices are no larger than actor prices;
prices of realized placements are no larger than wet prices, by applying
the star-beats-under-dive bound one axis at a time.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror
open scoped Ac
open Palet RotorSet TFun

variable {N N' C C' K : Ac.{0}} [Tensor N] [Tensor N'] [Tensor K]
variable [Abel C] [Measured C] [Abel C'] [Measured C']
variable {α ι κ : Type}

open Filter Topology
variable {I : Type} {U : UFrame I} {A : I → Gear}

namespace Press

variable {G : Palet N C} {D : Depot G} {F : TFun K N}
variable {J : ∀ i, TFun K (A i).N}
variable (M : Press D F U A J)

@[instance_reducible]
def clasp : Relay.Clasp M.p.d.f M.script.write (M.p.b.seq M.p.loom.e) :=
  Relay.ofTI M.p.agree

section

variable {Y : K} {E : N} {V : (i : I) → (A i).N}
variable {S : G.Cut (F Y ⊗ₒ E)} {S' : ∀ i, (A i).c.Cut (J i Y ⊗ₒ V i)}

def wet (Y : K) (E : N) (S : G.Cut (F Y ⊗ₒ E)) :=
  M.p.d.wet (E := D.ink.of E) (M.clasp.pin Y) S

theorem splashed {T : M.Plate E V} (h : T.View Y S S') :
    M.p.loom.H.c.Moves (M.p.loom.knit (M.p.b Y ⊗ₒ T.w) S')
      (M.p.loom.e.pairWire (aid _) T.iso.inv)
      (M.p.loom.H.c.swell (M.wet Y E S) T.sp) := by
  have m := ((M.p.d.splash (E := D.ink.of E) (M.p.agree.app Y) S).wr T.sp).seq
    (M.p.loom.H.c.moves_map _ (tAssoc ..).hom_isIso)
  refine h.moves.after m (Relay.pair M.p.loom.e (.refl _) T.iso.symm) ?_
  apply (Relay.pair M.p.loom.e (.refl _) T.iso.symm).inv_isIso.cancel_right.mp
  erw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  simp only [Plate.link, Relay.pair, pairWire]
  strings!

theorem beats (hD : D.Ready) (hA : ∀ i, (A i).On) {x : Spigot (F Y)}
    (h : D.Receipt E S x) (v : ∃ T : M.Plate E V, T.View Y S S')
    (x' : ∀ i, Spigot (J i Y))
    (d : ∀ i, (A i).c.Dives (V i) (S' i) (x' i)) :
    M.p.loom.H.c.Beats (M.clasp.drop (V := Y) (D.inkSpigot x h.allows))
      (M.p.loom.rain (M.p.b Y) x' (fun i => (d i).rank)) := by
  have hp := M.p.d.star (M.clasp.pin Y) S (M.p.loom.ranks hA) hD h.ink
  obtain ⟨T, v⟩ := v
  exact hp.beats _ ((M.p.loom.dive (M.p.b Y) x' _ T.w S' d T.iso.symm (M.splashed v)).drop T.rank)

end

theorem quote_legal (hD : D.Ready) (hA : ∀ i, (A i).On) : M.Quote := by
  intro α ι κ _ _ _ Y X Z E S x V S' x' hr hv hd s t s' t' hs ht vs vt b hb
  let y : ∀ j, Spigot (M.script.write (Y j)) := fun j => D.inkSpigot (x j) (hr j).allows
  have hy (j) : D.g.rank (y j).carrier = 1 := (hr j).dives.rank
  have fw := M.p.d.pay M.clasp hb y hy hs ht (fun i => (vs i).moves) (fun k => (vt k).moves)
  refine ⟨_, ?_, M.p.loom.pay M.p.bounded hb x' (fun i j => (hd i j).rank) s' t'⟩
  rw [← Depot.ink_pay M.script hb x hy (fun j => (hr j).allows)]
  refine le_trans ?_ fw
  apply div_le_div_of_nonneg_right _ M.p.loom.H.c.pos.le
  exact Board.pay_le _ _ (hb.map (M.p.b.seq M.p.loom.e))
    (fun j => M.beats hD hA (hr j) (hv j) _ (fun i => hd i j))

end Press

public theorem mirrorKit : MirrorKit where
  toBoardKit := boardKit
  quote hD hA M := M.quote_legal hD hA

end OAI.NumberTheory.Langlands.LatticeModifications.Mirror

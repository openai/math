module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Rider.Axis

/-!
# Cube earnings for a rider
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

namespace Recipe

open Filter
variable {q : Annual s p O H} {r : Recipe q D} {h : Heading D ι}

open Cube

namespace Rider

variable {ρ : Type} {P : Orchard ρ} {R : P.Road O} {e : P.Note}
    {w : Qty} {b : D}
    {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ j, StepOp (Y j) E}
    (ept : r.Rider R e w b f)
    (g : r.Valid h) (v : q.Ready) (t : Mild s) (team : Team s w Y)
    {x : Qty} {a : D}

include ept g v t team

variable [WageKit]

lemma cube
    (live : ∀ u : Vtx n, h.live (x + level u • w) (a + level u • b)) :
    OrdKS s x (fun u => r.duo.hi (a + level u • b))
      (fun u => r.duo.lo (a + level u • b)) f := by
  intro A m hm fit k
  let T := R.full ⊤ ⊤ n q.W (q.z (r.aperture a) A) (r.fee a) e
  let aper (u : Vtx n) := r.aperture (a + level u • b)
  let B (u : Vtx n) (i : I) := A i ∪ fill Y u i
  have rate (u : Vtx n) : T.a u = r.fee (a + level u • b) := by
    change r.fee a + level u • R.pull e.a = _
    rw [ept.fee,map_add,map_nsmul]
  have hi : q.high T aper = _ :=
    funext fun u => show q.plate _ _ = r.duo.hi (a + level u • b) by rw [rate]; rfl
  have lo : q.low T aper = _ :=
    funext fun u => show q.plate _ _ = r.duo.lo (a + level u • b) by rw [rate]; rfl
  rw [← hi, ← lo]
  obtain ⟨X,play,voucher⟩ := ept.play
  have walk := team.walks t
  have root : h.live x a := by simpa [level] using live (fun _ => false)
  apply (WageKit.ledger v).small
  refine (WageKit.ledger v).cubic R T ?_ aper B m ?_ f X play ?_ k (Nat.zero_le _)
  · exact ept.road.pairable_top ept.valid v.sound v.window ept.ample
      (g.fee_live root hm.toMark) ept.live
  · intro u _
    have stride := walk.fill t.union (team.trim_empty t) u
    have i := fit.fill u
    refine ⟨g.post (g.live (live u)).1 (hm.merge t.union stride i), ?_⟩
    change q.z _ _ + _ • R.w e.x = q.z _ _
    rw [ept.width]
    unfold Annual.z Recipe.z aper B
    rw [hm.width.temper_joined stride.width i.disj,
      ← map_nsmul, ← map_add, map_nsmul s.here, map_add r.aperture, map_nsmul r.aperture]
    rfl
  · intro j
    refine ⟨_,_,rfl,voucher j, ?_⟩
    intro u y e _
    refine ⟨?_, fit.after_fill walk e.src, ?_⟩
    · unfold aper
      rw [e.edge.level,succ_nsmul,← add_assoc,map_add]
    · apply Eventually.of_forall
      intro i
      unfold B
      rw [fill_after Y e, Finset.union_assoc]

lemma walks : WalksFee s r.duo h w b f where
  plain := team.plain
  raises := ept.raises
  pay := ept.pay g v t team
  cube _ _ := ept.cube g v t team

end Rider

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery

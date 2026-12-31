module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.RelayCore
public import OAI.NumberTheory.Langlands.OC.TabletRoof
public import OAI.NumberTheory.Langlands.OC.Realization.WindowTail

/-!
# Composite ordinary realization for synchronizing literals

`relayed_composite` supplies the active action compatibility needed
for literal synchronization. In fact `relay_act` identifies the bridges:
the ordinary ones with evident slices. The window compatibility
`relayRoof` upgrades to local arrows via the tail rule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {A B : ∀ i, (R i).Bundle} {A' B' : S.Bundle}
  {x : Bridge p A A'} {y : Bridge p B B'} [GoodModelAPI]

theorem OC.ReductionRoof.passes {a b : ℝ} {f g}
    (h : ReductionRoof v w a b x y f g) (br : PlaceBridge p v w) :
    br.mor x y f = g := by
  obtain ⟨_, _, z, e, j, iso, u, s⟩ := h
  have k : (br.mor y z (fun i => ((v i).reduce a b).map (e i))).Monic :=
    GoodBridge.mor_monic _ _ (.of_forall fun i => (iso i).monic)
  apply k.cancel.mp
  rw [← br.mor_seq, funext u, br.mor_reduce, br.mor_reduce, s]

end

namespace ArithmeticIntersections.Reel.Sync

open OC

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base} {s : I → OC.Scale}
  (r : Base.Relay U A B) (l : ∀ i, Lens (s i))
  (d : ∀ i, Realization (s i) (A i)) (a : PosReal)

abbrev activeSlice (X : Block) : ((Lens.sigma U l).space a X).Slice where
  space i := (l i).space a X
  grade _ := rfl
  basis _ _ := id
  injective _ _ := Function.injective_id
  eventually := .of_forall fun _ => .of_forall fun _ => Function.bijective_id

abbrev activeDisplay (X : Block) :
    Composite.Panel r d (.leaf ((Lens.sigma U l).space a X)) :=
  Composite.Display.leaf r.p (exhausts_full (fun i => (d i).full) U)
    (activeSlice l a X)

variable [PairTwistAPI]

abbrev activeBridge (X : Block) : Bridge r.p (fun i => active (l i) (d i) a X)
    (active (Lens.sigma U l) (Composite.realization r d) a X) :=
  (activeDisplay r l d a X).relayBridge r d

variable [GoodModelAPI] [PathAPI] [AdeleBoxBound] [WinAPI] [LocalAPI]

theorem relay_act (F : LField) (v : Place F)
    [∀ i, ((A i).place F v).Central] [(B.place F v).Central]
    (X Y : Block) (M : Ink X Y v.Comp) (h : M.Bound 0) :
    (r.place F v).LMaps (activeBridge r l d a X) (activeBridge r l d a Y)
      (fun i => act (l i) (d i) a v M)
      (act (Lens.sigma U l) (Composite.realization r d) a v M) := by
  let br := r.place F v
  let x := activeBridge r l d a X
  let y := activeBridge r l d a Y
  let l' := Lens.sigma U l
  let d' := Composite.realization r d
  have t i := (l i).sample_atMost_zero a h
  choose u e k using fun i => (d i).win_tail (.leaf _) (.leaf _) (by rfl) (t i)
  obtain ⟨z, e', k'⟩ := d'.win_tail (.leaf _) (.leaf _) (by rfl) (l'.sample_atMost_zero a h)
  have hz : br.formalMor x y u = z := by
    refine FB.ext fun w => ?_
    change br.mor x y (fun i => Place.tailAction w (u i)) = Place.tailAction w z
    rw [funext (fun i => k i w), k']
    exact ((activeDisplay r l d a X).relayRoof v r d (activeDisplay r l d a Y)
      (l'.sample a M) (-w) 0 rfl t).passes br
  have w := br.LMaps_formal x y u
  rw [hz] at w
  rw [← show (B.place F v).formalToL z = act l' d' a v M from e']
  exact w.congr (.of_forall fun i => e i)

theorem relayed_composite : Relayed r l d (Composite.realization r d) :=
  fun t => ⟨_, relay_act r l d t⟩

end ArithmeticIntersections.Reel.Sync
end OAI.NumberTheory.Langlands

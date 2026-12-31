module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningAPI.Lining

/-!
# Following a branch on the layer near the special fibre
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

structure Trickle (b : Branch R.toGround) (O : Layer S) where
  go : b.Reach O.t ⟶ O.space
  t {A : _} (x : b.Reach O.t A) : O.t.app (go.app x) = b.run.app (O.t.app x.val)
  base {A : _} (x : b.Reach O.t A) : O.base.app (go.app x) = O.base.app x.val
  sp {A : _} (x : b.Reach O.t A) : O.t.app x.val = (0 : R.Coord A) → go.app x = x.val

theorem trickles [LiningAPI R] (b : Branch R.toGround) (v : O.Valid) :
    Nonempty (Trickle b O) := by
  let base := prod.lift (b.enter O.t ≫ O.t ≫ b.run) (b.enter O.t ≫ O.base)
  let i : O.sp ⟶ b.Reach O.t :=
    ⟨fun x => ⟨x.val,show b.Clear _ from x.2.symm ▸ b.clear_zero⟩,fun _ _ => rfl⟩
  have sq : O.spIncl ≫ O.forget = i ≫ base := by
    ext A x
    apply Prod.ext
    · change O.t.app x.val = b.run.app (O.t.app x.val)
      rw [x.2, b.run_zero]
    · rfl
  obtain ⟨f,hf,hsp⟩ := LiningAPI.lift v base i O.spIncl sq
    (fun h => Subtype.ext <| congrArg (b.enter O.t).app h)
    (fun x hz => ⟨⟨x.val,(b.clear _ x).run hz⟩,rfl⟩)
  exact ⟨⟨f,
    fun x => congrArg (fun m => (m.app x).1) hf,
    fun x => congrArg (fun m => (m.app x).2) hf,
    fun x hz => congrArg (fun m => m.app ⟨_,hz⟩) hsp⟩⟩

namespace Trickle

variable (d : Trickle b O)

def tip (x : O.space A) (h : b.Clear (O.t.app x)) : O.space A := d.go.app ⟨x,h⟩

lemma t_tip (x : O.space A) (h) : O.t.app (d.tip x h) = b.run.app (O.t.app x) := d.t _

lemma base_tip (x : O.space A) (h) : O.base.app (d.tip x h) = O.base.app x := d.base _

lemma sp_tip (x : O.space A) (h) (hz : O.t.app x = (0 : R.Coord A)) : d.tip x h = x := d.sp _ hz

lemma tip_congr {x y : O.space A} {h h'} (e : x = y) : d.tip x h = d.tip y h' := by cases e; rfl

lemma map_tip (φ : A ⟶ B) (x : O.space A) (h) :
    O.space.map φ (d.tip x h) =
    d.tip (O.space.map φ x) (by rw [O.t.naturality]; exact h.map _) :=
  (d.go.naturality φ ⟨x,h⟩).symm

lemma allowed {x : O.space A} {q : S.inputs A} (hq : Allowed (O.t.app x) q) (h) :
    Allowed (O.t.app (d.tip x h)) q := by
  intro B φ e
  rw [t_tip,← b.run.naturality] at e
  exact hq φ ((h.map φ).run e)

lemma input_tip (x : O.space A) (h) (T : Trait S) :
    T.input.app (O.t.app (d.tip x h)) = (b.trait T).input.app (O.t.app x) := by
  rw [d.t_tip]
  exact (b.eval_trait (C:=R.Coord A) _ T).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma lift_tip [LiningAPI R] (v : O.Valid)
    (x : O.space A) (h) (q a) (ha hq) :
    O.lift q a (d.tip x h) ha (d.allowed hq h) =
      d.tip (O.lift q a x ha hq) (by rwa [O.t_lift]) := by
  have eq : O.forget.app (O.lift q a (d.tip x h) ha (d.allowed hq h)) =
      O.forget.app (d.tip (O.lift q a x ha hq) (by rwa [O.t_lift])) := by
    apply Prod.ext
    · change O.t.app _ = O.t.app _
      rw [O.t_lift, t_tip, t_tip, O.t_lift]
    · change O.base.app _ = O.base.app _
      rw [O.base_lift, base_tip, base_tip, O.base_lift]
  apply LiningAPI.ext v eq
  intro K φ _ hz
  rw [O.t_lift, t_tip,← b.run.naturality] at hz
  have hz' := (h.map φ).run hz
  rw [map_tip, sp_tip (x:=O.space.map φ _) (hz:=by rwa [O.t.naturality,O.t_lift])]
  rw [O.map_lift,O.map_lift]
  apply O.lift_congr rfl rfl
  rw [map_tip, sp_tip (hz:=by rwa [O.t.naturality])]

end Trickle
end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

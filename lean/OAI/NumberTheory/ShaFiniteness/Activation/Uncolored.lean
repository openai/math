module

public import OAI.NumberTheory.ShaFiniteness.Activation.Show
public import OAI.NumberTheory.ShaFiniteness.Activation.SceneSite
public import OAI.NumberTheory.ShaFiniteness.Activation.Replica
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage Obj

lemma warp_indic [FlagTheory.{1}] {C : Stage} [C.Full] {V : C.Obj}
    {f : V ⟶ₒ V} (hf : Function.Bijective f) (X : V.Cut) :
    warp f (indic X) = indic (f.map X) := by
  unfold warp indic
  rw [(warpIso f).toPush.push_ind, warpIso, dite_eq_left hf, Hom.rIso_apply]

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Stage.Obj

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

/-- Cut fixed by motions of addresses away from I. -/
def Still (I : Finset ℕ) (X : c.Cut) : Prop :=
  ∀ g : Gate, g.On (I : Set ℕ)ᶜ → (c.P.vert (Op.gate g)).Stable X

variable {c} {I : Finset ℕ} {X Y : c.Cut}

lemma Still.inf (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊓ Y) :=
  fun g hg => (h g hg).inf (k g hg)

lemma Still.sup (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊔ Y) :=
  fun g hg => (h g hg).sup (k g hg)

lemma Still.route (h : c.Still I X) {g : Gate} (hg : g.On (I : Set ℕ)ᶜ) :
    c.P.route (fun _ => g) (indic X) = indic X := by
  unfold BAction.route
  rw [warp_indic (c.P.gates_bijective _)]
  congr 1
  exact (h g hg).map_eq (c.P.vert_gate_bijective _).1


variable [PriceTheory] {x : c.S.State}

/-- A still cut cannot test positively against a marker. -/
lemma Still.nonpos (h : c.Still I X) (T : c.Tensor) (d : Disjoint I c.l.mark.bits)
    (hx : c.site.Marker c.l.mark.bits x) :
    pair (c.showFlag x) (indic X) ≤ 0 := by
  refine hx.replica T d (fun y => pair (c.showFlag y) (indic X))
      ?_ ?_ ?_ (√((actSlot c.q).width) * size (indic X)) ?_
  · erw [c.show_zero]
    simp
  · intro y z
    erw [c.show_cadd y z]
    exact pair_cadd ..
  · intro g hg
    change pair (c.showFlag (c.S.meter.act g x)) _ = _
    rw [c.show_act, ← h.route hg, c.P.pair_route, h.route hg]
  · intro y
    exact (pair_le ..).trans_eq (by erw [c.size_show]; exact mul_right_comm ..)


structure Uncolored (c : Scene d) (I : Finset ℕ) (X : c.Cut) : Prop where
  still : c.Still I X
  zero {x : c.S.State} (h : c.site.Marker c.l.mark.bits x) :
    pair (c.showFlag x) (indic X) = 0

namespace Uncolored

lemma bot : c.Uncolored I ⊥ where
  still _ _ := .bot
  zero _ := by rw [indic, ind_bot]; simp

lemma top : c.Uncolored I ⊤ where
  still _ _ := .top
  zero h := by erw [indic, ind_top, pair_anchor, c.len_show, h.len_zero]; ring

lemma inf_sup (T : c.Tensor) (d : Disjoint I c.l.mark.bits)
    (h : c.Uncolored I X) (k : c.Uncolored I Y) :
    c.Uncolored I (X ⊓ Y) ∧ c.Uncolored I (X ⊔ Y) := by
  have hi := h.still.inf k.still
  have hs := h.still.sup k.still
  suffices z : ∀ {x : c.S.State}, c.site.Marker c.l.mark.bits x →
      pair (c.showFlag x) (indic (X ⊓ Y)) = 0 ∧ pair (c.showFlag x) (indic (X ⊔ Y)) = 0 from
    ⟨⟨hi,fun hx => (z hx).1⟩,⟨hs,fun hx => (z hx).2⟩⟩
  intro x hx
  have a := pair_supermod (indic X) (indic Y) (c.showFlag x)
  rw [← ind_inf, ← ind_sup] at a
  simp_rw [← pair_comm (c.showFlag x)] at a
  constructor <;> linarith only [hi.nonpos T d hx, hs.nonpos T d hx, a, h.zero hx, k.zero hx]

lemma basis (T : c.Tensor) (d : Disjoint I c.l.mark.bits) :
    IsBasisLattice {X | c.Uncolored I X} where
  top_mem := top
  bot_mem := bot
  supClosed _ h _ k := (inf_sup T d h k).2
  infClosed _ h _ k := (inf_sup T d h k).1

open MeasureTheory

lemma factor (h : c.Still I X) (k : ℝ)
    (e : ∀ Z, len (c.S.realize c.slot Z ⊓ X) = len (c.S.realize c.slot Z) * k) :
    c.Uncolored I X where
  still := h
  zero {x} hx := by
    have hx0 : len x = 0 := hx.len_zero
    have ha : pair (c.showFlag x) (anchor k) = 0 := by
      rw [pair_anchor, c.len_show, hx0, mul_zero, mul_zero]
    rw [← ha, ← integral_layer_pair, ← integral_layer_pair (c.showFlag x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have et := e ⊤
    rw [c.embed.top] at et
    simp only [layer, indic, pair_ind, pair_anchor, len_ind, c.cut_show, e, et,
      mul_comm k]


lemma flag {z : c.Flag} (h : ∀ t, c.Uncolored I (cut z t))
    (hx : c.site.Marker c.l.mark.bits x) : pair z (c.showFlag x) = 0 := by
  rw [← integral_layer_pair]
  have l (t) : layer (fun X => pair (ind X) (c.showFlag x)) z t = 0 := by
    rw [layer, pair_comm, (h t).zero hx, pair_comm, (top (I := I)).zero hx]
    simp
  simp_rw [l]
  exact integral_zero _ _

end Uncolored
end OAI.NumberTheory.ShaFiniteness.Activation.Scene

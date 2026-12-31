module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.ScaleCore
public import OAI.NumberTheory.Langlands.OC.Prism.PrismScale
public import OAI.NumberTheory.Langlands.OC.Reindex.ReindexChanges
public import OAI.NumberTheory.Langlands.OC.Realization.WindowTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.OC.Prism.LeafDuo
import OAI.NumberTheory.Langlands.OC.PrismPair
import OAI.NumberTheory.Langlands.BF.BFComplete
import OAI.NumberTheory.Langlands.OC.LocalProof
import OAI.NumberTheory.Langlands.OC.Realization.Rendered
import OAI.NumberTheory.Langlands.OC.BudgetApprox

/-!
# Rescaled ordinary realization for synchronizing literals

`rescaled_prism` supplies the active action compatibility, using
the identity isomorphism. For this we combine the prism comparison
of windows with the tail rule. First we need the tail rule also when
inserting a spectator (e.g. a ribbon) on the right.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open CategoryTheory.Langlands
open scoped Ac
open ArithmeticIntersections

private lemma on_left {R : Arith} [R.SlopeTensor] {v : R.Place} [v.Central]
    {A B : R.Bundle} (T : R.Bundle) {f : Mor A.gen B.gen}
    {w F} (s : Stamp v (-w) 0 A B F f) (vis : v.Visible A B f)
    {g : Mor (v.atL A.inB) (v.atL B.inB)}
    (u : Mor (v.formalF (A.tensor T).inB) (v.formalF (B.tensor T).inB))
    (hu : (bd _).map u = v.bounded.map (g ▷ₐ v.atL T.inB))
    (close : v.HasBound (g - v.showing A B f) (-w)) :
    Arith.Place.tailAction w u = v.lftMap A T B F := by
  have k : v.Visible T T (aid _) := by
    rw [← T.map_aid]; exact Arith.Rendering.can_integral ..
  rw [(s.lft T).eq_print]
  refine (s.lft T).clear.tail ?_ u hu ?_
  · obtain ⟨_, d, i⟩ := vis
    obtain ⟨_, e, j⟩ := k
    exact ⟨_, d.add e, i.tensor j⟩
  · rw [v.showing_tensor vis k, v.showing_aid, ← sub_tMap]
    simpa using close.tensor (v.hasBound_aid _)

variable {s : Scale} {B : Base} (r : Realization s B)
variable [PathAPI] [AdeleBoxBound] [WinAPI] [LocalAPI] [B.R.SlopeTensor]
variable {F : LField} {v : Place F} [(B.place F v).Central]
local notation "p" => B.place F v

theorem Realization.win_tail_left (X Y : Wire s) {M : Mat X.space Y.space v.Comp}
    (T : B.R.Bundle) (g : X.space.grade = Y.space.grade) (h : M.AtMost 0) :
    ∃ u : Mor ((p).formalF ((r.obj X).tensor T).inB) ((p).formalF ((r.obj Y).tensor T).inB),
      (bd _).map u = (p).bounded.map (r.loc v X Y M ▷ₐ (p).atL T.inB) ∧
      ∀ w, Arith.Place.tailAction w u =
        (p).lftMap (r.obj X) T (r.obj Y) (r.win v (-w) 0 X Y M) := by
  have t : M.Tame := ⟨g, _, h⟩
  have b := (r.loc_bound v X Y t h).tensor ((p).hasBound_aid ((p).atL T.inB))
  rw [add_zero] at b
  obtain ⟨u, hu⟩ := BF.bound_integral b
  refine ⟨u, hu, fun w => ?_⟩
  obtain ⟨N, _, k, _, d⟩ := Mat.approx_one g v h (-Arith.width (-w) 0)
  have d' : (M - N.atPlace v).AtMost (-Arith.width (-w) 0) := by simpa using d.neg
  exact on_left T (r.stamp X Y h k.admissible d') (r.visible v k.admissible)
    u hu (r.loc_spec v X Y t N k.admissible _ (d'.mono (by simp [Arith.width])))

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open OC Arith
open scoped Ac

private theorem on_tail {R : Arith} {c : PosReal}
    {I : Ribbon R.B} {k : I.Valid}
    {v : R.Place} {w : (R.scale c).Place}
    {a b : ℝ} {n : ℕ} {A B : R.Bundle} {f g}
    (e : v.Scales w c) (ab : c * a = b)
    (h : (Prism.rescale c k).Duo v w (-a) 0 (-b) 0 n n A B f g) :
    e.carry ab ab (v.lftMap A (I.bun (Prism.charge c n)) B f) = g := by
  have z := h.rescale e (by rw [mul_neg, ab]) (mul_zero _)
  erw [Place.Scales.carry, ← Mor.seq_assoc]
  apply (e.tailId ab _).inv_isIso.cancel_right.mp
  erw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  exact Eq.symm z

variable {s : OC.Scale} {B : Base} (l : Lens s) (c : PosReal)
  {I : Ribbon B.R.B} (k : I.Valid) (d : Realization s B)

abbrev viaPrism : Realization (s.rescale c) (B.scale c) :=
  Prism.realization (.rescaling s c) (.rescale c k) (Prism.rescale_matches c k) d

variable [PathAPI] [AdeleBoxBound] [WinAPI] [LocalAPI] [B.R.SlopeTensor]

theorem rescale_act (a : PosReal) (F : LField) (v : Place F)
    [(B.place F v).Central] [((B.scale c).place F v).Central]
    (X Y : Block) (M : Ink X Y v.Comp) (h : M.Bound 0) :
    riseL B c v (act l d (a / c) v M ▷ₐ (B.place F v).atL (I.obj (fee c))) =
      act (l.rescale c) (viaPrism c k d) a v M := by
  let e := grows B c v
  have i := (l.rescale c).sample_atMost_zero a h
  obtain ⟨u, hu, f⟩ := d.win_tail_left (.leaf _) (.leaf _) (I.bun (fee c))
    (by rfl) (l.sample_atMost_zero (a / c) h)
  obtain ⟨z, hz, g⟩ := (viaPrism c k d).win_tail (.leaf _) (.leaf _) (by rfl) i
  let G W := (active l d (a / c) W).tensor (I.bun (fee c))
  have he : e.formalScale (A := G X) (B := G Y) u = z := by
    refine FB.ext fun b => ?_
    let ab := Place.Scales.div_eqn c b
    change e.carry ab ab (Place.tailAction _ u) = Place.tailAction b z
    rw [f, g]
    exact on_tail (k := k) e ab <| Prism.leaf_win_duo (A := B) (B := B.scale c)
      (.rescale c k) (.rescaling s c) (Prism.rescale_matches c k) d v (by rfl) i _ _ _ _
  exact (congrArg (e.lMap (A := G X) (B := G Y)) hu.symm).trans
    ((e.lMap_formalToL _).trans ((congrArg _ he).trans hz))

theorem rescaled_prism : Rescaled l c I d (viaPrism c k d) := by
  intro a
  refine ⟨fun _ => IsoA.refl _, ?_⟩
  intro F v _ _ X Y M h w
  have j (A : (B.scale c).R.Bundle) :
      w.ambToL (IsoA.refl A.obj).hom = aid _ := w.atL.map_aid _
  erw [j, j, Mor.seq_aid, Mor.aid_seq]
  exact rescale_act l c k d a F v X Y M h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

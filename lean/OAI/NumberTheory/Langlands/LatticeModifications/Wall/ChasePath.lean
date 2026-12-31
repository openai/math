module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReturnKick
public import OAI.NumberTheory.Langlands.LatticeModifications.Rebase

/-!
# Consequences of a successful meeting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Shape _root_.OAI.NumberTheory.Langlands.Witt MerTune

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
  {c r : ℝ} {d : S.Depths}

lemma MerTune.Concert.rebases {Q : Osc F} {u : C.MerTune Q} {v : C'.MerTune Q}
    (h : u.Concert v d r) : u.Rebases v :=
  ⟨fun i => ⟨_,(inv_mul_cancel_right ..).symm,(h.close i).pole⟩,
    fun ⟨i,j⟩ => ⟨_,(inv_mul_cancel_right ..).symm,(h.tail i j).pole⟩⟩

variable
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  {x : C.Path A} {y : C'.Path A}

lemma Path.realize [MatchAPI] {v : C'.MerTune (F.perf A)} (h : x.tune.Touch v) :
    ∃ y : C'.Path A, y.tune = v := by
  choose ys hy using fun z => (h.map (F.eval z)).attests (x.attests z)
  exact ⟨⟨v,ys,hy⟩,rfl⟩

namespace Window
variable (w : Window C C' c d r)
include w


lemma chase_pathTier [MatchAPI] (hx : x.tune.Soft r)
    {z : A →ₐ[F.K] F.K} {t : C'.Strings}
    {q} (le : q ≤ r) (hz : (x.evalTune z).Soft q)
    (ht : CrossNear d (x.strings z) t) :
    ∃ y : C'.Path A, x.tune.Rendezvous y.tune d q ∧ y.strings z = t := by
  obtain ⟨v,hv,h⟩ := w.chase hx le hz (x.attests z) ht
  obtain ⟨y,rfl⟩ := Path.realize hv.touch
  exact ⟨y,hv,(y.attests z).unique h⟩

lemma chase_path [MatchAPI] (hx : x.tune.Soft r)
    {z : A →ₐ[F.K] F.K} {t : C'.Strings}
    (ht : CrossNear d (x.strings z) t) :
    ∃ y : C'.Path A, x.tune.Rendezvous y.tune d r ∧ y.strings z = t :=
  w.chase_pathTier hx le_rfl (hx.map _) ht

lemma crossNear {u : C.MerTune F.osc} {v : C'.MerTune F.osc}
    (hu : u.Soft r) (h : u.Rendezvous v d r)
    {a : C.Strings} {b : C'.Strings} (ha : u.Attests a) (hb : v.Attests b) :
    CrossNear (d - Depths.const (c*r)) a b :=
  ((w.concert hu h).crossNear ha hb).mono fun i j =>
    sub_le_sub_left (show 6*(R.p : ℝ)^2*r ≤ c*r by linarith [w.le,w.nonneg]) (d i j)

variable (hx : x.tune.Soft r) (h : x.tune.Rendezvous y.tune d r)
include hx h


lemma path_crossNear (z) :
    CrossNear (d - Depths.const (c*r)) (x.strings z) (y.strings z) :=
  w.crossNear (hx.map _) (h.map _) (x.attests z) (y.attests z)

lemma voltage : x.voltage = y.voltage :=
  funext fun i => funext fun z => congrFun
    (((w.concert hx h).map _).voltage w (hx.map _) (x.attests z)) i

lemma harbor {b N} : x.Harbor b N → y.Harbor b N :=
  (w.concert hx h).rebases.harbor

end Window

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Depths.const_shift_sub (δ t : ℝ) :
    Depths.const (δ+t) - Depths.const t = (Depths.const δ : S.Depths) :=
  funext fun _ => funext fun _ => add_sub_cancel_right ..

lemma Window.shadows {δ : ℝ} (w : Window C C' c (.const (δ+c*r)) r)
    (hx : x.tune.Size r) (h : x.tune.Rendezvous y.tune (.const (δ+c*r)) r) :
    x.Shadows y δ :=
  ⟨w.agrees hx h, by simpa only [Depths.const_shift_sub] using w.path_crossNear hx.soft h,
    w.voltage hx.soft h,w.harbor hx.soft h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene


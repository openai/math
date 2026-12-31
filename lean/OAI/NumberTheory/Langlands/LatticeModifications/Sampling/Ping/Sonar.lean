module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Footprint
public import OAI.NumberTheory.Langlands.AG.UltraCharted
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Deck continuity, varying the time (variation on Wall.Footprint) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory Filter
open scoped Ultra

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {t : unitBall F.K}

structure Ping (Y : Deck O σ) (r : Reading D O) (F : FieldOver R.toGround) where
  t : unitBall F.K
  stone : D.Stone
  p : Pilot S F
  z : F.Vec σ
  x : Y.space F.ring
  ok : Y.Arrived r t stone p z x

namespace Ping

structure Duet (t : unitBall F.K) (δ : ℝ) (a b : Ping Y r F) : Prop where
  stone : a.stone = b.stone
  left : ‖a.t - t‖ ≤ Real.exp (-δ)
  right : ‖b.t - t‖ ≤ Real.exp (-δ)
  agree : Pilot.Aligned δ a.p b.p
  close (i) : ‖a.z i - b.z i‖ ≤ Real.exp (-δ)

lemma Duet.symm {δ} {a b : Ping Y r F} (h : Duet t δ a b) : Duet t δ b a :=
  ⟨h.stone.symm,h.right,h.left,h.agree.symm,fun i => (norm_sub_rev ..).trans_le (h.close i)⟩

variable {I : Type} {U : UFrame I} (M : Imprint F U)
    {δ : I → ℝ} (g : Tendsto δ U.f atTop)
    {a b : I → Ping Y r F} {X Z : Y.space (U.up F.ring)}
    (ha : U.Rep X (x ∘ a)) (hb : U.Rep Z (x ∘ b))

include ha

private lemma line (f : Y.space ⟶ R.line) (v : I → unitBall F.K)
    (e : ∀ i, core.proj R.p _ (f.app (a i).x) = v i) :
    core.proj R.p _ (f.app (Y.space.map M.send X)) = M.send (U.cls v) := by
  rw [f.naturality]
  refine (ConcreteCategory.congr_hom (core.map_proj R.p _) _).trans ?_
  exact congrArg M.send ((line_rep (ha.app f)).trans (congrArg U.cls (funext e)))

private lemma zval (i : σ) :
    core.proj R.p _ (Y.vec.app (Y.space.map M.send X) i) =
      M.send (U.cls (fun j => (a j).z i)) :=
  line M ha (Y.vec ≫ ⟨fun v => v i, fun _ _ => rfl⟩) _ fun j => (a j).ok.vec i

private lemma raw :
    U.Rep (O.base.app (Y.map.app X)) (fun i => (S.forget le_top).app (a i).p.data) :=
  ((ha.app Y.map).app O.base).congr (.of_forall fun i => (a i).ok.layer.data)

include g

private lemma tval (h : ∀ᶠ i in U.f, ‖(a i).t - t‖ ≤ Real.exp (-δ i)) :
    core.proj R.p _ (Y.t.app (Y.space.map M.send X)) = M.send (U.std t) := by
  rw [line M ha _ _ (fun i => (a i).ok.layer.param),← sub_eq_zero,← map_sub]
  exact M.dark g _ h

include hb

lemma echo [ChartedAPI R.k] [UltraCharted R.k] (hm : PerfectQP (R.meadow σ))
    (hy : Y.Valid) (ht : t ≠ 0) (h : ∀ᶠ i in U.f, Duet t (δ i) (a i) (b i)) :
    Y.space.map M.send X = Y.space.map M.send Z := by
  have ea := tval M g ha (h.mono (fun _ hi => hi.left))
  have eb := tval M g hb (h.mono (fun _ hi => hi.right))
  refine (hy.opens hm M.vc _ _ (ea.trans_ne (M.sees t ht))).unique rfl (Prod.ext ?_ ?_)
  · symm
    refine hy.layer.hose M.vc (K := U.H R.k) M.trace M.loc (Prod.ext ?_ ?_) ?_
    · apply (ConcreteCategory.bijective_of_isIso (core.proj R.p _)).1
      exact ea.trans eb.symm
    · change O.base.app (Y.map.app _) = O.base.app (Y.map.app _)
      rw [Y.map.naturality,Y.map.naturality,O.base.naturality,O.base.naturality]
      exact M.ink g (raw ha) (raw hb) (h.mono (fun _ hi => hi.agree))
    · change O.space.map M.trace (Y.map.app _) = O.space.map M.trace (Y.map.app _)
      rw [Y.map.naturality,Y.map.naturality,← Space.map_comp,← Space.map_comp,M.square]
      refine ((hy.layer.charted.repExact U (A := R.home) (VClosed.field R.k)).eq_iff
        ((ha.app Y.map).map F.red) ((hb.app Y.map).map F.red)).mpr ?_
      filter_upwards [h] with i hi
      simp only [Function.comp_apply,(a i).ok.layer.pick,(b i).ok.layer.pick,
        hi.agree.badge,hi.stone]
  · funext j
    symm
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p _)).1
    refine (zval M ha j).trans (Eq.trans ?_ (zval M hb j).symm)
    rw [← sub_eq_zero,← map_sub]
    exact M.dark g _ (h.mono (fun _ hi => hi.close j))

omit ha hb g

lemma plateau [ChartedAPI R.k] [UltraCharted R.k] (hm : PerfectQP (R.meadow σ))
    (hy : Y.Valid) (ht : t ≠ 0) :
    ∀ᶠ δ in atTop, ∀ a b : Ping Y r F, Duet t δ a b →
      Y.space.map F.red a.x = Y.space.map F.red b.x := by
  by_contra! bad
  choose δ d a b k n using frequently_atTop.mp bad
  let U : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  have g : Tendsto δ U.f atTop :=
    (tendsto_atTop_mono d tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨M⟩ := imprint_exists F U
  have exacts := hy.charted.repExact U (A := F.ring) F.ball_vClosed
  obtain ⟨_,ha⟩ := exacts.realize (x ∘ a)
  obtain ⟨_,hb⟩ := exacts.realize (x ∘ b)
  have e := echo M g ha hb hm hy ht (.of_forall k)
  have iff := (hy.charted.repExact U (A := R.home) (VClosed.field R.k)).eq_iff
    (ha.map F.red) (hb.map F.red)
  rw [← M.square,Space.map_comp,Space.map_comp,e] at iff
  obtain ⟨i,hi⟩ := (iff.mp rfl).exists
  exact n i hi

end Ping
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

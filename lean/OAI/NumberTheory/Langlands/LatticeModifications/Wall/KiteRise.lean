module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteHold
import OAI.NumberTheory.Langlands.AG.Wing.Wheel

/-! # Raising the raw level -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

namespace Reframe
open Shape
variable {R : Roster} {W : Shape R} {a b : ℕ∞}
    {X Y Z : Space R.k} {x : X ⟶ W.inputs} {y : Y ⟶ W.inputs} {z : Z ⟶ W.inputs}
    {P : Reframe a x} {Q : Reframe b y} {U : Reframe b z} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Equivariant.post_mono (hg : Q.Equivariant U g) (mg : Mono g)
    (h : P.Equivariant U (f ≫ g)) : P.Equivariant Q f where
  le := h.le
  inputs x := (hg.inputs _).symm.trans (h.inputs x)
  action _ _ _ := ((Space.mono_iff_injective g).mp inferInstance _)
    ((h.action ..).trans (hg.act ..).symm)

lemma Equivariant.arrow_iso (h : Q.Equivariant U g) [IsIso g] : IsIso h.map.arr := by
  rw [Space.isIso_iff_bijective]
  intro A
  have j := (Space.isIso_iff_bijective g).mp inferInstance A
  refine ⟨fun x y e => Arrow.ext (j.1 (congrArg Arrow.src e)) ?_, ?_⟩
  · exact (Actor.lower_refl _).symm.trans ((congrArg Arrow.actor e).trans (Actor.lower_refl _))
  · rintro ⟨z, a, w⟩
    obtain ⟨y, rfl⟩ := j.2 z
    rw [h.inputs] at w
    exact ⟨⟨y, a, w⟩, Arrow.ext rfl (Actor.lower_refl _)⟩

end Reframe

open GD AG.Wing

namespace Kite

variable {R : Roster} {W : Shape R} {T : Trait W} {ι : Type}
variable {l m : ℕ} {n : ℕ+} {K : Kite W ι l}

def Sings (Z : Lug W l) : Prop :=
  Approximable R.p Z.gd ∧ ∃ d, SmoothModel R.p Z.space d

lemma Sings.rise (tr : Moves R) {Z : Lug W l} {Z' : Lug W m}
    (s : Sings Z') (h : l ≤ m) {f : Z'.space ⟶ Z.space}
    (sq : IsPullback f Z'.map Z.map (W.forget (by exact_mod_cast h)))
    (eq : Z'.act.Equivariant Z.act f) :
    Sings (Z.rise h) := by
  have b := Z.rise_pullback h
  let e := sq.isoIsPullback _ _ b
  have v : Z'.act.Equivariant (Z.rise h).act e.hom :=
    .of_two b (Z.rise_equivariant h) (Z.rise h).equivariant
      (by simpa [e] using eq) (by simpa [e] using Z'.equivariant) le_rfl
  have := v.arrow_iso
  obtain ⟨a, d, c⟩ := s
  have := c.1
  have := Zariski.of_iso e
  exact ⟨(tr v.map).mp a, d, (PerfectEquiv.of_isIso R.p e.hom).smoothModel_iff.mp c⟩

lemma eq_drop (T : Trait W) (h : l ≤ m) :
    ((Layer.plain W m).reframe T).Equivariant ((Layer.plain W l).reframe T) (totalDrop W h) :=
  ⟨show (l : ℕ∞) ≤ m from by exact_mod_cast h,
   fun _ => rfl, fun _ x w => Prod.ext rfl (w.forget_act _ x.2)⟩


namespace Gear

variable (g : K.Gear T n)

lemma s_eq : K.F.rs ≫ K.F.π = g.hold.S.map ≫ W.olive l := by
  rw [K.F.rs_π, g.good.flam]
  rfl

lemma q_eq : K.F.rq ≫ K.F.π = g.hold.Q.map ≫ W.olive l := by
  rw [K.F.rq_π, g.good.flam]
  rfl

private lemma prune {h : l ≤ m} {Z : Lug W l} {Z' : Lug W m} {a : Z'.space ⟶ Z.space}
    (sq : IsPullback a (Z'.map ≫ W.olive m) (Z.map ≫ W.olive l) (totalDrop W h)) :
    IsPullback a Z'.map Z.map (W.forget (by exact_mod_cast h)) := by
  refine .mk' ((cancel_mono (W.olive l)).mp sq.w)
    (fun _ _ _ e v => sq.hom_ext e (by rw [← Category.assoc, ← Category.assoc, v])) ?_
  intro V b c e
  have v : b ≫ Z.map ≫ W.olive l = (c ≫ W.olive m) ≫ totalDrop W h := by
    rw [← Category.assoc, e]; rfl
  exact ⟨_, sq.lift_fst _ _ v, (cancel_mono (W.olive m)).mp (sq.lift_snd _ _ v)⟩

lemma rises (tr : Moves R) {J : Kite W ι m} (g' : J.Gear T n) (h : l ≤ m)
    (he : J.Above K h) :
    Sings (g.hold.S.rise h) ∧ Sings (g.hold.Q.rise h) := by
  have e := Stem.pull_eq he
  obtain ⟨r, sq, ⟨a, sa⟩, b, sb⟩ := Fire.wheel g.foot g'.foot (totalDrop W h) e

  have er : g'.hold.M.act.Equivariant g.hold.M.act r := by
    refine g'.sling.slide_eqv g.sling (eq_drop T h).map rfl (eq_drop T h) rfl ?_
    refine g.lamp.blowup.equivariant' g.lamp.ideal _ _ _ _ sq.w
      g'.lamp.blowup.domain g'.lamp.airy ?_
    rw [QIdeal.pull_comp, ← Stem.ideal_pull, e]
    exact g'.lamp.blowup.dense
  have ap := g'.approximates tr
  constructor
  · refine Sings.rise tr (Z' := g'.hold.S) ⟨ap.1, g'.smooth_s⟩ h (f := a)
      (prune (h := h) (Z := g.hold.S) (Z' := g'.hold.S) ?_)
      (g.eq_rs.post_mono g.foot.mono_rs ?_)
    · rw [← g.s_eq, ← g'.s_eq]
      exact sa.paste_vert sq
    · erw [sa.w]; exact g'.eq_rs.trans er
  · refine Sings.rise tr (Z' := g'.hold.Q) ⟨ap.2, g'.smooth_q⟩ h (f := b)
      (prune (h := h) (Z := g.hold.Q) (Z' := g'.hold.Q) ?_)
      (g.eq_rq.post_mono g.foot.mono_rq ?_)
    · rw [← g.q_eq, ← g'.q_eq]
      exact sb.paste_vert sq
    · erw [sb.w]; exact g'.eq_rq.trans er

lemma ascends [GearAPI R] (tr : Moves R) (s : K.Strong T n) (h : l ≤ m) :
    Sings (g.hold.S.rise h) ∧ Sings (g.hold.Q.rise h) := by
  obtain ⟨_, b, c⟩ := s.lift h
  obtain ⟨g'⟩ := GearAPI.gear b
  exact g.rises tr g' h c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Gear

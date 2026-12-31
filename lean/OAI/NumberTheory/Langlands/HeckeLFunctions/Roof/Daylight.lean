module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Shine
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Faithful
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Bounds

/-!
# The generic realization theorem

Summary interface for det:axis(2,3), det:faithful.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical Filter _root_.Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] {n : ℕ}

structure Daylight (D : Family T) (L : T.Level) (M : Mosaic T n) where
  sky {X Y : B.R.N} (t : Pose L n → B.R.view.A X Y) (f : M.S.A X Y) : Prop
  domain {X Y : B.R.N} (t : Pose L n → B.R.view.A X Y) :
    Born L t ↔ ∃ f, sky t f
  bij {X Y : B.R.N} {f g : M.S.A X Y} {t u} :
    sky t f → sky u g → (t = u ↔ f = g)
  fixed {X Y : B.R.N} (h : Mor X Y) :
    sky (fun _ => B.R.view.i.map h) (M.S.i.map h)
  add {X Y : B.R.N} {f g : M.S.A X Y} {t u} :
    sky t f → sky u g → sky (t+u) (f+g)
  seq {X Y Z : B.R.N} {f : M.S.A X Y} {g : M.S.A Y Z} {t u} :
    sky t f → sky u g → sky (fun a => t a ≫ₐ u a) (f ≫ₐ g)
  tensor {X Y X' Y' : B.R.N} {f : M.S.A X Y} {g : M.S.A X' Y'} {t u} :
    sky t f → sky u g →
      sky (X := X ⊗ₒ X') (Y := Y ⊗ₒ Y') (fun a => t a ⊗ₐ u a) (f ⊗ₐ g)
  motion {X Y : B.R.N} (b : Fin n → T.Z) {f : M.S.A X Y} {t} :
    sky t f → ∃ g : M.S.A X Y, sky (fun a => t (project L b * a)) g ∧
      M.graph g = T.act b (M.graph f)
  unary {X Y : B.R.N} (j : Fin n) {h} (hh : (L.wire X).Strict (L.wire Y) h) :
    ∃ f : M.S.A X Y, sky (fun a => L.arrowTr (a j) (L.liftArrow h)) f ∧
      ∀ {i : Fin n} (m : BasedTMap (H L).F (V D i L).F),
        Entrance j m → Displays D i L f (m.arrow h)
  gate {X Y : B.R.N} (i j : (Context.free L.ground.Z n).Label) (ne : i.leg ≠ j.leg)
      {d : L.Z → L.Z → B.R.view.A X Y} {U} (hd : L.denoms.Has U d) :
    ∃ f, sky (fun a => d (i.eval a) (j.eval a)) f ∧ f.IsIso
  display {X Y : B.R.N} {f : M.S.A X Y} {t} (hf : sky t f) {L'} (l : L ≤ L') (i) :
    ∃ g, Displays D i L' f g
  ranks {X Y : B.R.N} {f : M.S.A X Y} {t} (hf : sky t f)
      {a : ℕ → Pose L n} (h : Separating a atTop) :
    Tendsto (fun m => B.R.view.rank (t (a m))) atTop (𝓝 (M.S.rank f))
  spec {X Y : B.R.N} {f : M.S.A X Y} {t} (hf : sky t f) (a) :
    Tendsto (shadow L (t a)) (remote L) (𝓝 (B.R.view.rank (t a))) ∧
      B.R.view.rank (t a) ≤ M.S.rank f
  detects {X Y : B.R.N} {f : M.S.A X Y} {t} (hf : sky t f) (ne : f ≠ 0) :
    ∃ a, ∀ᶠ x in remote L, 0 < shadow L (t a) x
  bright {X Y : B.R.N} {f : M.S.A X Y} {t} (hf : sky t f)
      {b} (h : Growth t b) {i L' g} (hg : Displays D i L' f g) :
    Bright ((V D i L').bundle X) ((V D i L').bundle Y) g b

set_option backward.isDefEq.respectTransparency.types false in
theorem daylight [B.Valid] [T.Valid] [ActiveAPI] [InsertionAPI] [GoodModelAPI]
    [HavePointCore] [SecantAPI] {D : Family T} {L : T.Level}
    (s : Morning L) (d : D.Good) (a : Access D)
    (hn : 0 < n) (M : Mosaic T n) (C : Fan.Chart T n) :
    ∃ r : Daylight D L M, ∀ ⦃X Y : B.R.N⦄ t (f : M.S.A X Y),
      r.sky t f ↔ Born L t ∧ Runs M C L t f := by
  have := s.scores
  exact ⟨{
    sky t f := Born L t ∧ Runs M C L t f
    domain t := ⟨fun h => (s.run M C h).imp fun _ => And.intro h,
      fun ⟨_,h,_⟩ => h⟩
    bij := fun h k => by
      constructor
      · rintro rfl; exact h.2.eq k.2
      · rintro rfl; exact s.faithful h.1 h.2 k.1 k.2
    fixed f := ⟨s.fixed hn f, (wide M C L).image f⟩
    add h k := ⟨h.1.add k.1, h.2.add k.2⟩
    seq h k := ⟨h.1.seq k.1, h.2.seq k.2⟩
    tensor h k := ⟨h.1.tensor k.1, h.2.tensor k.2⟩
    motion b _ _ h :=
      ⟨_, ⟨move_born L (project L b) h.1, h.2.motion b⟩, (M.toWireLens.act_graph _ b _).symm⟩
    unary j g h := by
      obtain ⟨f,hf,eq⟩ := s.unary M C g j
      refine ⟨f, ⟨?_, hf⟩, fun {i} m e => ?_⟩
      · refine (Wires.Denoms.Generated.unary ⟨j,1⟩
          ((s.scores.strict_liftArrow _).mpr h)).congr ?_
        intro x
        simp [Context.Label.eval]
        rfl
      · obtain ⟨p,hp⟩ := s.valid.full ((H L).F.genGraph g)
        rw [Displays, ← m.cut_genGraph, ← hp, e p, eq, s.lid _ hp]
    gate i j ne _ _ h := by
      obtain ⟨b,f,h,k⟩ := s.gate M C i j ne h
      exact ⟨f,⟨b,h⟩,k⟩
    display h _ l i := h.2.displays d a i l
    ranks h _ k := h.2.image_rank k
    spec h z := ⟨s.shadow_remote ((s.compatibility h.1).strict z), s.rank_bound h.1 h.2 z⟩
    detects h := s.detects h.1 h.2
    bright h _ k _ _ _ hg := s.bright d a h.1 h.2 k hg
  }, fun _ _ _ _ => Iff.rfl⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

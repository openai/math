module
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lift

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Resonance
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Bound
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-! Anchors certify a tower map family's transfer. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : x ⟶ₜ y}

/-- A pair of lattices joined across the portal at source and at target,
witnessing boundedness of a family. -/
structure Anchor (l : S.TLink X x) (m : S.TLink Y y) (f : X.Arrow Y) where
  src : X.Lats
  dst : Y.Lats
  src' : x.Lat
  dst' : y.Lat
  js : l.Join src src'
  jd : m.Join dst dst'
  sends : ∀ᶠ i in s.filter, (f i).Sends (src i) (dst i)

theorem Bounded.anchor (p : l.Bounded m f) : Nonempty (Anchor l m f) :=
  let ⟨t, h⟩ := p
  ⟨_, _, _, _, l.join_root, m.join_root.down t, h⟩

namespace Anchor

variable (a b c d : Anchor l m f)

include a in
theorem bounded : l.Bounded m f :=
  bounded_of_sends a.js.bound a.jd.bound a.sends

def down (a : Anchor l m f) (t : ℝ) : Anchor l m f :=
  ⟨_, _, _, _, a.js.down t, a.jd.down t, a.sends.mono fun _ hi => hi.down t⟩

instance : LE (Anchor l m f) where
  le a b := (∀ᶠ i in s.filter, a.src i ≤ b.src i) ∧ ∀ᶠ i in s.filter, a.dst i ≤ b.dst i

theorem le_down : ∀ᶠ t in atBot, a ≤ b.down t :=
  (a.js.near b.js).upper.and (a.jd.near b.jd).upper

theorem down_le : ∀ᶠ t in atTop, a.down t ≤ b :=
  (b.js.near a.js).lower.and (b.jd.near a.jd).lower

theorem common : ∃ c, a ≤ c ∧ b ≤ c :=
  let ⟨_, h⟩ := ((a.le_down a).and (b.le_down a)).exists
  ⟨_, h⟩

def win : a.src'.window b.src' ⟶ₒ a.dst'.window b.dst' :=
  (l.window a.js b.js).map (m.window a.jd b.jd) (f.peek _ _ _ _)

section
variable {a b}

theorem down_mono (h : a ≤ b) (t : ℝ) : a.down t ≤ b.down t :=
  ⟨h.1.mono fun _ hi => Lat.down_mono t hi, h.2.mono fun _ hi => Lat.down_mono t hi⟩

theorem le_src (h : a ≤ b) : a.src' ≤ b.src' := a.js.le b.js h.1
theorem le_dst (h : a ≤ b) : a.dst' ≤ b.dst' := a.jd.le b.jd h.2

end

private theorem self_le : a ≤ a :=
  ⟨.of_forall fun _ => le_rfl, .of_forall fun _ => le_rfl⟩

variable [D.Strict]

theorem win_trim {a b c d : Anchor l m f} (h : a ≤ c) (k : b ≤ d) (z) :
    Lat.trim (le_dst h) (le_dst k) (a.win b z) =
      c.win d (Lat.trim (le_src h) (le_src k) z) := by
  rw [← Lat.peek_eq, ← Lat.peek_eq,
      ← window_peek a.jd b.jd c.jd d.jd h.2 k.2,
      ← window_peek a.js b.js c.js d.js h.1 k.1]
  unfold win
  rw [← Obj.Hom.comp_apply, ← Obj.Hom.comp_apply (g := (l.window c.js d.js).map _ _)]
  refine DFunLike.congr_fun (Link.square _ _ _ _ ?_) z
  filter_upwards [a.sends, b.sends, c.sends, d.sends, h.1, h.2, k.1, k.2]
    with i u v p q s r t e
  exact Tower.Hom.peek_square' u v p q s t r e

theorem win_shift {a b c d : Anchor l m f} (t : ℝ)
    (h : a.down t ≤ c) (k : b.down t ≤ d) (z) :
    Lat.peekShift t _ _ c.dst' d.dst' (a.win b z) =
      c.win d (Lat.peekShift t _ _ c.src' d.src' z) := by
  rw [← m.resonant a.jd b.jd c.jd d.jd t h.2 k.2,
      ← l.resonant a.js b.js c.js d.js t h.1 k.1]
  unfold win
  apply Swing.square
  filter_upwards [a.sends, b.sends, c.sends, d.sends, h.1, h.2, k.1, k.2]
    with i u v p q s r t' e z
  exact Tower.Hom.peek_square u v p q t s t' r e z

/-- Realizing the desired base windows. -/
structure Fits (a : Anchor l m f) (f' : x ⟶ₜ y) : Prop where
  sends : f'.Sends a.src' a.dst'
  peek (t) : a.win (a.down t) =
    f'.peek a.src' (a.src'.down t) a.dst' (a.dst'.down t)

variable {a b}

theorem Fits.unique_le (h : a.Fits f') (k : b.Fits g') (p : a ≤ b) : f' = g' := by
  ext z
  obtain ⟨s, hs⟩ := (a.src'.ev_mem_down z).exists
  obtain ⟨w, hw, rfl⟩ := Lat.mem_down.mp hs
  rw [Tower.Hom.map_roll, Tower.Hom.map_roll]
  suffices f' w = g' w by rw [this]
  apply sub_eq_zero.mp
  apply b.dst'.sep_down
  intro t
  have e := win_trim p (down_mono p t)
    (a.src'.cls (a.down t).src' ⟨w, hw⟩)
  rw [Lat.trim_cls, h.peek, k.peek] at e
  erw [Tower.Hom.peek_cls h.sends (h.sends.down t),
       Tower.Hom.peek_cls k.sends (k.sends.down t), Lat.trim_cls] at e
  exact (b.dst'.cls_eq_cls ..).mp e

theorem Fits.peek_any (h : a.Fits f') (k : b.Fits f') :
    a.win b = f'.peek a.src' b.src' a.dst' b.dst' := by
  obtain ⟨t, ht⟩ := (a.down_le b).exists
  ext z
  obtain ⟨x, rfl⟩ := a.src'.cls_surj b.src' z
  rw [Tower.Hom.peek_cls h.sends k.sends]
  have e := win_trim a.self_le ht (a.src'.cls (a.down t).src' x)
  rw [h.peek] at e
  erw [Tower.Hom.peek_cls h.sends (h.sends.down t), Lat.trim_cls, Lat.trim_cls] at e
  exact e.symm

omit [D.Strict] in
@[simp] theorem down_zero (a : Anchor l m f) : a.down 0 = a := by
  cases a
  simp [down]

theorem fits_exists (a : Anchor l m f) : ∃ f', a.Fits f' := by
  have down_le' {r s t} (h : s ≤ r+t) : (a.down r).down t ≤ a.down s :=
    ⟨.of_forall fun _ => Lat.down_down_le _ h, .of_forall fun _ => Lat.down_down_le _ h⟩
  obtain ⟨f', h, k⟩ := Lat.liftHom a.src' a.dst' (fun r s => (a.down r).win (a.down s))
    (by
      intro t r s u v hr hs z
      rw [← Lat.peekShift_eq, ← Lat.peekShift_eq]
      exact (win_shift t (down_le' hr) (down_le' hs) z).symm)
  refine ⟨f', h, fun t => ?_⟩
  have e : (a.down 0).win (a.down t) =
      f'.peek (a.down 0).src' (a.down t).src' (a.down 0).dst' (a.down t).dst' :=
    (k 0 t).symm.trans (Tower.Hom.peek_eq (h.down _) (h.down _)).symm
  rw [down_zero] at e
  exact e

theorem Fits.maps (h : a.Fits f') :
    l.Maps m f f' := by
  have e (b : Anchor l m f) : b.Fits f' := by
    obtain ⟨c, hc, hc'⟩ := a.common b
    obtain ⟨_, hcw⟩ := fits_exists c
    obtain ⟨_, hbw⟩ := fits_exists b
    rwa [h.unique_le hcw hc, ← hbw.unique_le hcw hc']
  refine ⟨a.bounded, ?_, ?_⟩
  · exact fun h k p => (e ⟨_, _, _, _, h, k, p⟩).sends
  · exact fun h k ha hb p q => (e ⟨_, _, _, _, h, ha, p⟩).peek_any (e ⟨_, _, _, _, k, hb, q⟩)

end Anchor
end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness

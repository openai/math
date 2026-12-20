/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.SlopeX
public import OAI.NumberTheory.RankCircuits.Collision.Bridge
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Dye

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Session
variable {R} {r : Grove} (S : Session R r)

variable {i : ℤ} {s : Slot} {d : ℝˢ}

abbrev barCar (h : r.Tag ε i s) (k : Size d ε) := S.hot.bar h k

abbrev barInk (_S : Session R r) (s : Slot) (d : ℝˢ) :=
  z.main.barDye s (r.has z) .canon (z.main.G.res d)

lemma ink_hom (s : Slot) (k : Size d ε) :
    (S.barInk s d).Homothetic (z.main.G.res d) :=
  z.main.barDye_homothetic _ (R.lightBar k).1.le (R.lightBar k).2 _

lemma ink_ok (h : r.Tag ε i s) (k : Size d ε) : Proportional (S.barInk s d) :=
  ⟨(R.car (S.sector h)).volume,(S.barCar h k).volume,_,S.ink_hom s k⟩

lemma bar_seen {h : r.Tag ε i s} (k : Size d ε) {f X}
    (a : (R.car (S.sector h)).Seen f X) :
    (S.barCar h k).Seen (fun x => f (Assembly.axis (r.θ z) i x, 0))
      ((S.barInk s d).map X) := by
  rw [barInk, Station.barDye, ← Curve.Bundle.barDy_eq]
  exact S.hot.specialize h k a


variable (h : r.Tag ε i s) (k : Size d ε)

def slopeBar (h : r.Tag ε i s) (k : Size d ε) : Slope (r.tube z.main s d) where
  tail x := S.barInk s d ((R.slopeX (S.sector h)).tail x)
  legal := by legal
  nested _ _ a b l := (S.barInk s d).mono ((R.slopeX (S.sector h)).nested a b l)
  fair a := by
    rw [(S.ink_hom s k).dim, (S.ink_hom s k).total, (R.slopeX (S.sector h)).fair a]
    ring

lemma tailBar (x) :
    (S.slopeBar h k).tail x =
      (r.into z.main s d).image (z.main.suffixY s r.p .canon x) := by
  rw [← z.main.paint_suffix (S.live h) (r.has z)]
  rfl

variable {W : z.main.H.Obj}

lemma tailBar_image (u : r.tube z.main s d ⟶ₕ W) (x) :
    u.image ((S.slopeBar h k).tail x) =
      (u.comp (r.into z.main s d)).image (z.main.suffixY s r.p .canon x) := by
  rw [S.tailBar, Hom.image_comp]


lemma tickBar (x) (h' : r.Tag ε i (s.thin x)) :
    (S.slopeBar h k).Tick (S.barCar h k) x (S.barCar h' k)
      ((z.main.resY s (s.thin x) r.p .canon).bar (z.main.G.res d)) := by
  have p := S.hot.bar_res h h' k (s.thin_le x)
  refine ⟨p,?_,(S.hot.bar_law h' k).trans (S.hot.bar_law h k).symm⟩
  apply Sub.eq_of_le_of_dim_ge
  · rw [S.tailBar, ← Hom.preimage_bot, ← Hom.image_le, Grove.into, Hom.bar_image_toBar,
        Station.suffixY]
    have e : ∀ {U V : z.main.H.Obj} (f : U ⟶ₕ V), f.image f.ker = ⊥ :=
      fun f => eq_bot_iff.mpr (Hom.image_le.mpr le_rfl)
    rw [e, Hom.image_bot]
  change _ ≤ (S.barInk s d (z.main.res s (s.thin x)).ker).dim
  rw [ker_dim p.epi, (S.ink_hom s k).dim, (S.ink_hom s k).total,
      (S.ink_hom _ k).total, ker_dim (z.main.res_surj (S.live h) (s.thin_le x)), mul_sub]

lemma silentBar : (S.slopeBar h k).Silent (S.barCar h k) :=
  Slope.silent _ _ fun x p e => ⟨_,_,_,S.tickBar h k x (tag_thin h p e)⟩


lemma bar_adjoin {f X} (a : (R.car (S.sector h)).Seen f X) (t : ℝ) :
    ((S.barInk s d).map (adjoin X t (z.main.rampX s))).nd
      (adjoin ((S.barInk s d).map X) t (S.slopeBar h k).flag) ≺ 1 := by
  refine Slope.bridge (R.slopeX (S.sector h)) _ _ _ (S.ink_ok h k)
      (fun _ _ => rfl) a (S.bar_seen (h:=h) k a) ?_ t
  intro x p e
  have h' := tag_thin h p e
  refine ⟨_,_,_,_,_,_,R.tickX (S.sector h) (S.sector h'), S.tickBar h k x h',
    fun Y b => ⟨_, S.bar_seen (h:=h') k b, ((S.ink_ok h' k).ntr Y).symm⟩⟩

end Session
end OAI.NumberTheory.RankCircuits.Collision

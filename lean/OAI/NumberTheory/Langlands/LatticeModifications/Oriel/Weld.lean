module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Lathe
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Stereoscope.Solder
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Weld via zero-yaw fees -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


section
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι}
variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {r : Ruler M D (Line ℚ d)} {s : Stencil σ ι}

lemma film_map (h : B.Cast) (k : r.Calibrated B.edict s)
    (w : B.seeds.Obj) {i j} (f : i ⟶ j)
    (a : (B.studio.film k.pencil).live w i)
    (b : (B.studio.film k.pencil).live w j) :
    (B.studio.film k.pencil).map w f =
    ((Abacus.mk B.stamp r).roll B).map w f :=
  h.map w (p := k.pencil.f.obj i) (q := k.pencil.f.obj j)
    (k.toRuns.go f) a b
end

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable (k : Stereoscope t U F a m d) (v : Monocle t U F a m)

namespace Stereoscope

abbrev raw := (bare x U F m).studio.film k.cal.pencil
abbrev paidRaw := (t.bill U F a m).studio.film k.cal'.pencil

structure Flush : Prop where
  cast : (bare x U F m).Cast
  paid : (t.bill U F a m).Cast
  zero (w i) : (k.slot w i).tag.yaw = 0
  live (w i) (l : k.raw.live w i) :
    k.paidRaw.live ((t.entrance U F a m).obj w) i
  val (w i) (l : k.raw.live w i) : Monocle.Val U F a m (k.slot w i)


variable {k}

def weld (h : k.Flush) :
    ((k.paidRaw.pre (t.entrance U F a m)).post v.see.inRoll).Match k.raw where
  live := h.live _ _
  iso w i l := v.feeIso (h.val _ _ l) (h.zero w i)
  test w {i j} f h₁ b := by
    let w' := (t.entrance U F a m).obj w
    change v.see.inRoll.map (k.paidRaw.map w' f) ≫ _ = _ ≫ k.raw.map w f
    erw [film_map h.cast k.cal w f h₁ b,
      film_map h.paid k.cal' w' f (h.live _ _ h₁) (h.live _ _ b)]
    let d := Abacus.mk (bare x U F m).stamp k.ruler
    exact v.natural_fee (h.val _ _ h₁) (h.val _ _ b)
      (v.whole _ (h.zero w j)) (d.nav (bare x U F m) w f)
  edge {w u} e i h₁ b := by
    let d := Abacus.mk (bare x U F m).stamp k.ruler
    have h₀ := v.natural_fee (h.val _ _ h₁) (h.val _ _ b)
      (v.whole _ (h.zero u i)) (d.stroke (bare x U F m) e i)
    cases e <;> exact h₀

def solder (h : k.Flush) (Y : Mint (bare x U F m).studio.heart) :
    Solder Y k v where
  join := (weld v h).post Y.up
  valuable := h.val
  fits _ _ l :=
    (Y.up.map_comp (v.fee (h.val _ _ l)) _).symm.trans
      (congrArg Y.up.map (v.fee_target (h.val _ _ l)))

end Stereoscope
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

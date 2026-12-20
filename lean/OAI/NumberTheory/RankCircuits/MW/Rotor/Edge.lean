/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

namespace Pack
variable {R} (P : R.Pack)
open Book Stage Tariff

variable (x : C.Loop)

/-- Global exchange certificate between target and source.
`ε` is a place-disjoint expansion; `a` the coefficient. -/
def Exchange (z w : Ink) (s t : P.Sheet) (δ : Tariff C.k) :=
  ∃ (ε : Tariff C.k) (a : C.k.K), S.Fund ε ∧ δ.Apart ε ∧ S.Lite a ∧
    let h := C.const a * C.lamp x (z-w)
    C.Sign (stamp C z + ε - stamp C w) h ∧
    ∀ q, C.Sign (stamp C z + ε - δ + post C.E 0)
      (P.eval x z s q - h * P.eval x w t q)

variable {P x} {z w : Ink} {s t : P.Sheet} {δ : Tariff C.k}

theorem Exchange.test (e : P.Exchange x z w s t δ) (f : S.Fund δ)
    (m : R.Mark z) (k : R.Mark w)
    {U} (u : (baseLabel S).Cheap U)
    {D} (h : (P.score x w t).image D ≤ U) :
    P.source.send D (P.score x z s) ≤
      (Rotor.label S z).cut ((flash S x (z-w)).image U) ⊔
        (S.label (stamp C z - δ)).cut ⊤ := by
  obtain ⟨ε,a,g,apart,lite,sign,change⟩ := e
  have src := k.fund.modest
  have dest := m.fund.modest
  have ext := dest.add g.modest
  have diamond := ext.diamond f g apart
  rw [add_sub_cancel_right] at diamond

  let h₀ := C.const a * C.lamp x (z-w)
  let H := C.listen S.s h₀
  have soft := sign.soft (ext.sub src)

  have arrow : (Rotor.label S w).Arrow (S.label (stamp C z + ε)) H :=
    sign.transfer src ext
  have B := (m.sub k).cheap x u
  refine diamond.test (P.score_arrow x m s) (arrow.comp (P.score_arrow x k t))
    ?_ (U:=H.image U) ?_ ((cheap ext).mpr (cheap_image u src ext arrow))
    ((cheap dest).mpr B) ?_
  · apply source_arrow
    intro q
    have id : ((P.score x z s) - H.comp (P.score x w t)).comp (P.single q) =
        C.listen S.s (P.eval x z s q - h₀ * P.eval x w t q) := by
      rw [listen_sub S.live (P.eval_soft x m _ _)
        (soft.mul (P.eval_soft x k _ _)), listen_mul S.live soft (P.eval_soft x k _ _)]
      change _ = P.note x z s q - H.comp (P.note x w t q)
      rw [←coordinate,←coordinate]
      ext; simp
    rw [id]
    exact Sign.send S.modest_zero (ext.sub f.modest) (spare_post S)
      (by rw [sub_zero]; exact change q)
  · rw [Hom.image_comp]; exact H.image_mono h
  · have eq : H = (C.listen S.s (C.const a)).comp (flash S x (z-w)).hom := by
      rw [flash, ((m.sub k).works x).sound S.live]
      exact listen_mul S.live (lite_soft lite) ((m.sub k).works x).soft
    rw [eq, Hom.image_comp]
    exact scalar_leak lite B

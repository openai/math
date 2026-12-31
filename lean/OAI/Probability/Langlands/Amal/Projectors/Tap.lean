module

public import OAI.Probability.Langlands.Amal.Projectors.Prism
public import OAI.NumberTheory.Langlands.Port.Tensor
public import OAI.NumberTheory.Langlands.Port.TensorEnd
import OAI.NumberTheory.Langlands.WirePlaceLabel
import OAI.NumberTheory.Langlands.Ctx.Emb.PositionPair
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-!
# Stamp a label in a port

We reason primarily via action on projectors. Cylinders (including
triple positions) are examples of such stamping.
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open Port Meter Ctx WireSys
open scoped Ac

variable {A : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {X Y Z : A}
  {G : Type} [MeasurableSpace G]

private abbrev sys (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] [TensorMeasured A] :=
  ofCategory A

private theorem exists_tap (p : Port X Y) :
    ∃ f : RankHom ((ofCategory A).pred X) ((ofCategory A).pred Y),
      ∀ (G : Type) [MeasurableSpace G] (m : Stamp X G) (D),
        prism (m.push f) D = p.insert (prism m D) := by
  obtain ⟨Z,e,rfl⟩ := p.exists_mk
  refine ⟨((sys A).rankIso e).comp ((sys A).rankCyl Z), fun G _ m D => ?_⟩
  rw [← push_push]
  change prism ((m.cyl Z).iso e) D = _
  rw [prism_iso, prism_cyl, insert_mk]

public def outlet (p : Port X Y) :
    RankHom ((ofCategory A).pred X) ((ofCategory A).pred Y) :=
  (exists_tap p).choose

public theorem outlet_pos (p : Port X Y) (h : 0 < len A Y) : 0 < (outlet p).scale := by
  have he := (outlet p).rk_apply ⊤
  rw [map_top, (ofCategory A).rk_top, (ofCategory A).rk_top, mass_ofCategory,
    mass_ofCategory] at he
  exact pos_of_mul_pos_left (he ▸ h) ((len A).nonneg _)

public abbrev tap (p : Port X Y) (m : Stamp X G) : Stamp Y G :=
  m.push (outlet p)

public theorem prism_tap (p : Port X Y) (m : Stamp X G) (D) :
    prism (tap p m) D = p.insert (prism m D) :=
  (exists_tap p).choose_spec _ m D

public theorem tap_tap (p : Port X Y) (q : Port Y Z) (m : Stamp X G) :
    tap q (tap p m) = tap (p.trans q) m := by
  refine prism_ext fun D _ => ?_
  rw [prism_tap,prism_tap,prism_tap,insert_trans]

public theorem tap_lcyl (X : A) (m : Stamp Y G) :
    tap (inr X Y) m = m.lcyl X := by
  refine prism_ext fun D _ => ?_
  rw [prism_tap,insert_inr,prism_lcyl]

private theorem tap_place {α : Type} {x y : Ctx α} (e : x.Emb y) (L : α → A)
    (m : Stamp (x.eval L) G) :
    tap (e.port L) m = m.place e L := by
  unfold place rankPlace
  rw [← push_push]
  refine prism_ext fun D _ => ?_
  change _ = prism ((m.cyl _).iso _) D
  rw [prism_iso,prism_cyl,prism_tap,Emb.port,insert_mk]

public abbrev t12 (X Y Z : A) : Port (X ⊗ₒ Y) (X ⊗ₒ Y ⊗ₒ Z) :=
  (refl X).tensor (inl Y Z)
public abbrev t13 (X Y Z : A) : Port (X ⊗ₒ Z) (X ⊗ₒ Y ⊗ₒ Z) :=
  (refl X).tensor (inr Y Z)

public theorem tap_12 (m : Stamp (X ⊗ₒ Y) G) (Z : A) :
    tap (t12 X Y Z) m = m.cyl12 Z := by
  have h := tap_place (Emb.pair (.refl (leaf X)) (.inl (leaf Y) (leaf Z))) id m
  rw [place_12, Emb.port_pair, Emb.port_refl, Emb.port_inl] at h
  exact h

public theorem tap_13 (m : Stamp (X ⊗ₒ Z) G) (Y : A) :
    tap (t13 X Y Z) m = m.cyl13 Y := by
  have h := tap_place (Emb.pair (.refl (leaf X)) (.inr (leaf Y) (leaf Z))) id m
  rw [place_13, Emb.port_pair, Emb.port_refl, Emb.port_inr] at h
  exact h

end OAI.Probability.Langlands.Amal.Projectors

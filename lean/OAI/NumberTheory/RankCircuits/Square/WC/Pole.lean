/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable [C.Compact] [W.Graded]

@[elab_without_expected_type]
theorem Arrow.pole {f f'} (hf : a.Arrow b f f') (k : t.Speed := t.fast) :
    a.pole b f k =ₐ[t.h.v] 0 := by
  have h := (a.arrow_id.pair hf).d_image (a.arrow_fst b) (by ext; simp) ⊤ k
  rw [← Hom.graphOver_eq_image,Hom.graphOver_top,d_top _ k] at h
  unfold Bundle.pole
  rtrop -triggers only [h]

variable (a b c e)

theorem pole_id (k : t.Speed := t.fast) : a.pole a (Hom.id X) k =ₐ[t.h.v] 0 :=
  a.arrow_id.pole k

theorem pole_zero (k : t.Speed := t.fast) : a.pole b 0 k =ₐ[t.h.v] 0 :=
  (a.arrow_zero b).pole k

theorem pole_inverse (f : X ⟶ₕ Y) (g : Y ⟶ₕ X)
    (hfg : f.comp g = Hom.id _) (hgf : g.comp f = Hom.id _)
    (k : t.Speed := t.fast) :
    a.pole b f k - a.vol k =ₐ[t.h.v] b.pole a g k - b.vol k := by
  have h := (a.arrow_swap b).d_image (b.arrow_swap a) (by ext <;> simp) f.graph k
  have e : (Hom.swap ..).image f.graph = g.graph := by
    ext x
    simp [hx_mem,El.exists_pair,El.ext_iff]
    constructor
    · intro u
      rw [← u]
      simpa using Hom.congr hgf x.snd
    · intro u
      rw [← u]
      simpa using Hom.congr hfg x.fst
  rw [e] at h
  unfold pole
  rtrop -triggers only [h]

theorem pole_inv (f : X ⟶ₕ Y) (hi : f.Bijective) (k : t.Speed := t.fast) :
    b.pole a (f.inv hi) k =ₐ[t.h.v] a.pole b f k + b.vol k - a.vol k := by
  rtrop -triggers only [a.pole_inverse b f (f.inv hi) (by ext; simp) (by ext; simp) k]

private def switch (X Y Z R : C.Obj) :
    (X ×ₕ Y) ×ₕ Z ×ₕ R ⟶ₕ (X ×ₕ Z) ×ₕ Y ×ₕ R :=
  ((Hom.fst ..).prod (Hom.fst ..)).pair ((Hom.snd ..).prod (Hom.snd ..))

omit [C.Compact] in
private theorem arrow_switch :
    ((a ×ᵥ b) ×ᵥ c ×ᵥ e).Arrow ((a ×ᵥ c) ×ᵥ b ×ᵥ e)
      (switch X Y Z R) (fun _ => switch ..) :=
  ((a.arrow_fst b).prod (c.arrow_fst e)).pair ((a.arrow_snd b).prod (c.arrow_snd e))

theorem pole_prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ R) (k : t.Speed := t.fast) :
    (a ×ᵥ c).pole (b ×ᵥ e) (f.prod g) k =ₐ[t.h.v] a.pole b f k + c.pole e g k := by
  have h := (arrow_switch a b c e).d_image (arrow_switch a c b e)
    (by ext; simp [switch]) (f.graph.prod g.graph) k
  have eh : (switch ..).image (f.graph.prod g.graph) = (f.prod g).graph := by
    ext
    simp [switch,hx_mem,El.exists_pair,El.ext_iff]
  rw [eh] at h
  unfold pole
  rtrop -triggers only [h, a.vol_prod c k, (a ×ᵥ b).d_prod (c ×ᵥ e) f.graph g.graph k]

theorem pole_comp (f : X ⟶ₕ Y) (g : Y ⟶ₕ Z) (k : t.Speed := t.fast) :
    a.pole c (g.comp f) k ≤ₐ[t.h.v] a.pole b f k + b.pole c g k := by
  have h := (a ×ᵥ b).push_d (a ×ᵥ c) ((Hom.id X).prod g) f.graph k
  have he : f.graph ⊓ ((Hom.id X).prod g).ker = ⊥ := by
    ext x
    by_cases hx : x.fst = 0
    · by_cases hy : x.snd = 0
      · simp [El.ext_iff,hx,hy]
      · simp [El.ext_iff,hx,hy, Ne.symm hy]
    · simp [El.ext_iff,hx]
  rw [← Hom.graph_comp_eq_image,he,d_bot _ k] at h
  have eq := a.pole_prod a b c (Hom.id X) g k
  have zero := a.pole_id k
  unfold pole at h eq zero ⊢
  rtrop -triggers only [h,eq,zero]

/-- Precomposition by a structural arrow. -/
theorem pole_after_arrow {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'}
    (hf : a.Arrow b f f') (g : Y ⟶ₕ Z) (k : t.Speed := t.fast) :
    a.pole c (g.comp f) k ≤ₐ[t.h.v] b.pole c g k := by
  rtrop -triggers only [a.pole_comp b c f g k, hf.pole k]

/-- Postcomposition by a structural arrow. -/
theorem pole_before_arrow {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {g g'}
    (hg : b.Arrow c g g') (f : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole c (g.comp f) k ≤ₐ[t.h.v] a.pole b f k := by
  rtrop -triggers only [a.pole_comp b c f g k, hg.pole k]

theorem pole_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (k : t.Speed := t.fast) :
    a.pole (b ×ᵥ c) (f.pair g) k ≤ₐ[t.h.v] a.pole b f k + a.pole c g k := by
  have e : f.pair g = (f.prod g).comp ((Hom.id X).pair (Hom.id X)) := by ext <;> simp
  rw [e]
  rtrop -triggers only [(b ×ᵥ c).pole_after_arrow (a.arrow_id.pair a.arrow_id) (f.prod g) k,
    a.pole_prod b a c f g k]

theorem pole_copair (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) (k : t.Speed := t.fast) :
    (a ×ᵥ b).pole c (f.copair g) k ≤ₐ[t.h.v] a.pole c f k + b.pole c g k := by
  have e : f.copair g = (Hom.plus _).comp (f.prod g) := by ext; simp
  rw [e]
  rtrop -triggers only [(a ×ᵥ b).pole_before_arrow c.arrow_plus (f.prod g) k,
    a.pole_prod c b c f g k]

theorem pole_add (f g : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole b (f+g) k ≤ₐ[t.h.v] a.pole b f k + a.pole b g k := by
  change a.pole b ((Hom.plus Y).comp (f.pair g)) k ≤ₐ[t.h.v] _
  rtrop -triggers only [a.pole_before_arrow b.arrow_plus (f.pair g) k, a.pole_pair b b f g k]

theorem pole_neg (f : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole b (-f) k =ₐ[t.h.v] a.pole b f k := by
  have aux (f : X ⟶ₕ Y) : a.pole b (-f) k ≤ₐ[t.h.v] a.pole b f k := by
    rw [show -f = (-Hom.id Y).comp f by ext; simp]
    exact a.pole_before_arrow b.arrow_id.neg f k
  have h := aux (-f)
  rw [neg_neg] at h
  rtrop -triggers only [h,aux f]

theorem pole_sub (f g : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole b (f-g) k ≤ₐ[t.h.v] a.pole b f k + a.pole b g k := by
  rw [sub_eq_add_neg]
  rtrop -triggers only [a.pole_add b f (-g) k, a.pole_neg b g k]
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square

namespace OAI.NumberTheory.RankCircuits.HX.Sizes
open Square.Curve.Bundle
attribute [scoped trop_trigger pole] pole_nonneg
end OAI.NumberTheory.RankCircuits.HX.Sizes

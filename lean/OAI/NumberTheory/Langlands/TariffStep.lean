module

public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic
public import OAI.NumberTheory.Langlands.ARTariff
import OAI.NumberTheory.Langlands.AR.Passive.PassiveBasic

/-!
# Transitions of the fixed-window realization

A passive transition induces a functor between the mono comma categories.
It carries the panel action. The exchange of two such transitions lifts to
the mono comma category. This will be used in stabilizing the rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ImageCost

theorem cost_push_iso {I : Type} {C : Ac} {D : I → Ac} [∀ i, Abel (D i)]
    {F : ∀ i, AF C (D i)} (c : ImageCost F)
    {X Y} (f : Mor (C := C) X Y) (hf : f.IsIso) (U : Cut F X) :
    c.cost _ (push F f U) = c.cost _ U := by
  apply le_antisymm (c.cost_push _ _)
  obtain ⟨g, hg, -⟩ := hf
  have h := c.cost_push g (push F f U)
  rwa [← push_seq, hg, push_id] at h

end ImageCost

namespace AR.Tariff

open CategoryTheory.Langlands

variable {I V Ω : Type} {n : I → ℝ} (p : Tariff n V)
    {R S S' : AR n}

abbrev localF (F : Hom R S) (v : V) := F.loc (p.e v)

abbrev wi (F : Hom R S) (X : p.cat R) (v : V) :
    IsoA (p.localF F v (p.W R v (p.row R X))) (p.W S v (F.row (p.row R X))) :=
  F.winIso (p.e v) (p.row R X) _ _

theorem square {F : Hom R S} (c : F.Cell F) (X : p.cat R) (v : V)
    (inc : Mor (p.W S v (F.row (p.row R X))) (p.localF F v (p.loc R v X)))
    (h : (p.wi F X v).hom ≫ₐ inc = (p.localF F v).map (Dock.inc X v)) :
    (p.W S v).map (c.row.app (p.row R X)) ≫ₐ inc =
      inc ≫ₐ (c.loc (p.e v)).app (p.loc R v X) := by
  have k :
      (c.loc (p.e v)).app _ ≫ₐ (p.wi F X v).hom =
        (p.wi F X v).hom ≫ₐ (p.W S v).map (c.row.app (p.row R X)) :=
    c.winIso_sq ..
  apply (p.wi F X v).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← k, Mor.seq_assoc, ← Mor.seq_assoc (p.wi F X v).hom, h]
  exact (AT.natural ..).symm

variable {L : Panel.Law Ω} {P : Passive Ω R S} (h : P.Valid L)

@[instance_reducible]
def upObj (X : p.cat R) : p.cat S where
  row := P.row (p.row R X)
  loc v := p.localF P.toHom v (p.loc R v X)
  inc v := (p.wi P.toHom X v).inv ≫ₐ (p.localF P.toHom v).map (Dock.inc X v)
  monic v := (p.wi P.toHom X v).inv_monic.seq ((h.loc _).exact.map_monic (Dock.monic ..))

theorem upObj_inc (X : p.cat R) (v) :
    (p.wi P.toHom X v).hom ≫ₐ Dock.inc (p.upObj h X) v =
      (p.localF P.toHom v).map (Dock.inc X v) :=
  IsoA.hom_inv_seq ..

def upMor {X Y : p.cat R} (f : Mor X Y) : Mor (p.upObj h X) (p.upObj h Y) :=
  Dock.arrow (P.row.map ((p.row R).map f))
    (fun v => (p.localF P.toHom v).map ((p.loc R v).map f)) fun v => by
      have k :
          (p.localF P.toHom v).map ((p.W R v).map ((p.row R).map f)) ≫ₐ
            (p.wi P.toHom Y v).hom = (p.wi P.toHom X v).hom ≫ₐ
              (p.W S v).map (P.row.map ((p.row R).map f)) :=
        P.winIso_nat ..
      apply (p.wi P.toHom X v).hom_isIso.cancel_left.mp
      rw [← Mor.seq_assoc, ← k, Mor.seq_assoc, upObj_inc, ← AF.map_seq,
          ← Mor.seq_assoc, upObj_inc, ← AF.map_seq]
      exact congrArg _ (Dock.square f v)

@[instance_reducible]
def up : AF (p.cat R) (p.cat S) where
  obj := p.upObj h
  map := p.upMor h
  map_aid _ := Dock.ext (P.row.map_aid _) fun _ => (P.loc _).map_aid _
  map_seq _ _ := Dock.ext (P.row.map_seq _ _) fun _ => (P.loc _).map_seq _ _
  map_add _ _ := Dock.ext (P.row.map_add _ _) fun _ => (P.loc _).map_add _ _

theorem up_loc {X Y : p.cat R} (f : Mor X Y) (v : V) :
    (p.loc S v).map ((p.up h).map f) =
      (p.localF P.toHom v).map ((p.loc R v).map f) := rfl

def play : Panel.Action Ω (p.up h) := fun g =>
  { app := fun X => Dock.arrow ((P.rowOp g).app (p.row R X))
      (fun v => (P.locOp (p.e v) g).app (p.loc R v X))
      (fun v => p.square (P.op g) X v _ (p.upObj_inc h X v))
    natural := fun f => Dock.ext ((P.rowOp g).natural ((p.row R).map f))
      (fun v => (P.locOp (p.e v) g).natural ((p.loc R v).map f)) }

theorem play_row (w : Panel.Word Ω) (X) :
    (p.row S).map (((p.play h).eval w).app X) = (P.rowOp.eval w).app (p.row R X) := by
  induction w with
  | atom => rfl
  | id => rfl
  | seq _ _ ix iy => simp [ix, iy]
  | compl _ ix => simp [ix]; rfl

theorem play_loc (w : Panel.Word Ω) (X) (v : V) :
    (p.loc S v).map (((p.play h).eval w).app X) =
      ((P.locOp (p.e v)).eval w).app (p.loc R v X) := by
  induction w with
  | atom => rfl
  | id => rfl
  | seq _ _ ix iy => simp [ix, iy]
  | compl _ ix => simp [ix]; rfl

theorem play_algebraic : (p.play h).Algebraic := by
  intro _ _ r X
  refine Dock.ext ?_ (fun v => ?_)
  · rw [p.play_row, p.play_row, h.row_alg r]
  · rw [p.play_loc, p.play_loc, h.loc_alg _ r]

variable {X : p.cat R}

def raise (D : p.Cut R X) : p.Cut S (p.up h X) :=
  fun v => (p.localF P.toHom v).sub (D v)

theorem raise_image {Y : p.cat R} (f : Mor X Y) :
    p.raise h (ImageCost.image (p.loc R) f) =
      ImageCost.image (p.loc S) ((p.up h).map f) :=
  funext fun v => (h.loc (p.e v)).exact.sub_range _

def color (w : Panel.Word Ω) (D : p.Cut R X) : p.Cut S (p.up h X) :=
  ImageCost.push (p.loc S) (((p.play h).eval w).app X) (p.raise h D)

theorem color_apply (w : Panel.Word Ω) (D : p.Cut R X) (v : V) :
    p.color h w D v =
      (((P.locOp (p.e v)).eval w).app (p.loc R v X)).push
        ((P.loc (p.e v)).sub (D v)) := by
  rw [color, ImageCost.push, play_loc]
  rfl

theorem color_image {Y : p.cat R} (w : Panel.Word Ω) (f : Mor X Y) :
    p.color h w (ImageCost.image (p.loc R) f) =
      ImageCost.image (p.loc S) ((p.up h).map f ≫ₐ ((p.play h).eval w).app Y) := by
  rw [ImageCost.image_seq, color, raise_image]

theorem color_compl (w : Panel.Word Ω) (D : p.Cut R X) :
    p.raise h D ≤ p.color h w D ⊔ p.color h w.compl D := by
  intro v
  rw [Pi.sup_apply, color_apply, color_apply, Panel.Action.eval, AT.sub_app, AT.id_app]
  exact fun x hx => ⟨_,⟨x,hx,rfl⟩,_,⟨x,hx,rfl⟩,by simp⟩

theorem color_compl_le (c : ImageCost (p.loc S)) (w : Panel.Word Ω) (D : p.Cut R X) :
    c.cost _ (p.raise h D) ≤ c.cost _ (p.color h w D) + c.cost _ (p.color h w.compl D) :=
  (c.mono _ (p.color_compl h w D)).trans (c.cost_sup ..)

variable {Q : Passive Ω S S'} (k : Q.Valid L)

theorem up_inc (X : p.cat R) (v) :
    (p.wi P.toHom X v).hom ≫ₐ Dock.inc (p.up h X) v =
      (p.localF P.toHom v).map (Dock.inc X v) :=
  p.upObj_inc h X v

theorem up_inc₂ (X : p.cat R) (v) :
    (p.wi (P.seq Q.toHom) X v).hom ≫ₐ Dock.inc (p.up k (p.up h X)) v =
      (p.localF (P.seq Q.toHom) v).map (Dock.inc X v) := by
  change ((p.localF Q.toHom v).map (p.wi P.toHom X v).hom ≫ₐ
    (p.wi Q.toHom (p.up h X) v).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc, up_inc, ← AF.map_seq, up_inc]
  rfl

theorem swaps_rectangle {A B C : Ac} [Abel A] [Abel B] [Abel C]
    {F : AF A B} {G : AF B C} {a : Panel.Action Ω F} {b : Panel.Action Ω G}
    (s : AT (F.seq G) (F.seq G)) (hs : ∀ X, (s.app X).IsIso)
    (hswap : Passive.Swaps a b s) (hf : F.Exact) (hg : G.Exact)
    {X : A} (w : Panel.Word Ω) (U : Sb X) :
    (s.app X).push (G.sub (((a.eval w).app X).push (F.sub U))) =
      ((b.eval w).app (F X)).push (G.sub (F.sub U)) := by
  rw [hg.sub_push, ← Mor.seq_push, hswap.eval, Mor.seq_push,
    ← hf.seq_sub, s.push_sub _ (hs _).epic]

theorem swap_color (swap : P.HasSwap Q) (c : ImageCost (p.loc S'))
    (w : Panel.Word Ω) (D : p.Cut R X) :
    c.cost _ (p.raise k (p.color h w D)) = c.cost _ (p.color k w (p.raise h D)) := by
  obtain ⟨s, hs⟩ := swap
  let y := p.up k (p.up h X)
  let f : Mor y y :=
    Dock.arrow (s.row.app (p.row R X))
      (fun v => (s.loc (p.e v)).app (p.loc R v X))
      (fun v => p.square s X v _ (p.up_inc₂ h k X v))
  have hf := Dock.isIso f (hs.iso.row _) (fun v => hs.iso.loc _ _)
  rw [← c.cost_push_iso f hf]
  congr 1
  funext v
  rw [ImageCost.push, raise, color_apply, color_apply]
  exact swaps_rectangle _ (hs.iso.loc _) (hs.loc _) (h.loc _).exact (k.loc _).exact w (D v)

theorem raise_inc (v) (U : Sb (p.W R v (p.row R X))) :
    (p.localF P.toHom v).sub ((Dock.inc X v).push U) =
      (Dock.inc (p.up h X) v).push (P.winSub (p.e v) U) := by
  have e : (p.localF P.toHom v).Exact := (h.loc _).exact
  rw [e.sub_push, ← p.up_inc h, Mor.seq_push]
  rfl

abbrev rect (w : Panel.Word Ω) (u : p.Generic R X) : p.Generic S (p.up h X) := P.rect w u

theorem color_sup (w : Panel.Word Ω) (D E : p.Cut R X) :
    p.color h w (D ⊔ E) = p.color h w D ⊔ p.color h w E := by
  funext v
  rw [color_apply, Pi.sup_apply, (h.loc _).exact.sub_sup, Mor.push_sup, Pi.sup_apply,
    color_apply, color_apply]

variable {w : Panel.Word Ω} {r : ℝ} (hp : L.Prices w r)
include hp

theorem color_spec (u : p.Generic R X) :
    p.color h w (p.spec R u) = p.spec S (p.rect h w u) := by
  funext v
  rw [color, ImageCost.push, raise, spec, spec, p.raise_inc h,
    ← Mor.seq_push, ← Dock.square, Mor.seq_push, play_row]
  exact congrArg _ (h.winRect_sp hp u (p.e v) _ _)

theorem rk_color (D : p.Cut R X) (v) :
    rk (p.color h w D v) = rk (D v) * r := by
  rw [color_apply]
  exact (AT.sb_push_sub _ (len _) (h.loc _).exact _).trans (h.loc_prices _ hp _)

theorem gap_color (D E : p.Cut R X) (v) :
    gap (p.color h w D v) (p.color h w E v) = gap (D v) (E v) * r := by
  rw [gap_eq, ← Pi.sup_apply, ← color_sup, p.rk_color h hp, p.rk_color h hp,
    gap_eq, sub_mul]
  rfl

theorem extra_color (D : p.Cut R X) (u) (v) :
    p.extra S (p.color h w D) (p.rect h w u) v = p.extra R D u v * r := by
  rw [extra, ← p.color_spec h hp]
  exact p.gap_color h hp ..

variable [Fintype V]

theorem bill_color (D : p.Cut R X) (u) :
    p.bill S (p.color h w D) (p.rect h w u) = p.bill R D u * r := by
  have hr : rk (p.rect h w u) = rk u * r := h.sb_rect hp u
  simp only [bill, hr, sum, p.extra_color h hp, add_mul, Finset.sum_mul, mul_assoc]

theorem cost_color (D : p.Cut R X) (u) :
    p.cost S (p.color h w D) (p.rect h w u) ≤ p.cost R D u * r := by
  rw [cost, p.bill_color h hp, cost,
    EReal.right_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hp.bounds.1)
      (EReal.coe_ne_top _), EReal.neg_mul, EReal.coe_mul]
  exact add_le_add (EReal.neg_le_neg_iff.mpr (h.rect_le hp u)) le_rfl

theorem cap_color (rFlat : R.Flat) (sFlat : S.Flat) (D : p.Cut R X) :
    p.cap S (p.color h w D) ≤ p.cap R D * r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu⟩ := p.exists_lt rFlat (lt_add_of_pos_right (p.cap R D) hε)
  calc
    _ ≤ (p.cap R D + ε) * r := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_mul]
      exact (p.cap_le sFlat _ _).trans ((p.cost_color h hp D u).trans <|
        mul_le_mul_of_nonneg_right hu.le (EReal.coe_nonneg.mpr hp.bounds.1))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right hε.le hp.bounds.2)

end AR.Tariff

end OAI.NumberTheory.Langlands

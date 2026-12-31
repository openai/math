module

import OAI.NumberTheory.Langlands.DG.Scope
import OAI.NumberTheory.Langlands.DG.TwNatural

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Data
public import OAI.NumberTheory.Langlands.DG.Presented

/-! # Sliding diagrams -/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open _root_.CategoryTheory Limits DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace Incline

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
  {C : DGCat.{0}}

/-- Profile: increasing displacement depending on level. -/
abbrev Profile := ℤ →o ℚ

def horizontal (a : ℚ) : Profile := ⟨fun _ => a, monotone_const⟩

/-- Level respects all nonzero arrows. -/
def Rises (l : A → ℤ) : Prop :=
  ∀ ⦃a b : A⦄ (f : a ⟶ b), f ≠ 0 → l a ≤ l b

variable (R : Incline C) (l : A → ℤ) (F : Enh (cpx A) C)

def Clear : Prop :=
  ∀ a b s t, C.NoNeg (R.ob s (F.ob (cpx.single A a))) (R.ob t (F.ob (cpx.single A b)))

/-- Sliding the diagram F along R.
For each profile we have a new enhanced diagram. They vary functorially
with profile. At horizontal profile these are ordinary translates.
Moreover, applying a mark which advances along R has the effect of shifting the
profile, even detecting the marking arrow as an enhanced transformation.
-/
structure Roll where
  diag : Profile → Enh (cpx A) C
  vertex (p : Profile) (a : A) : (diag p).ob (cpx.single A a) ≅
    R.ob (p (l a)) (F.ob (cpx.single A a))
  natural (p) {a b} (f : a ⟶ b) (lab : l a ≤ l b) :
    (diag p).h.map ((cpx.ι A).map f) ≫ (vertex p b).hom =
      (vertex p a).hom ≫
      (R.act (p (l a))).h.map (F.h.map ((cpx.ι A).map f)) ≫
      (R.step (p.monotone lab)).app _
  advance {p q} : p ≤ q → (diag p ⟶ diag q)
  advance_vertex {p q} (s : p ≤ q) (a) :
    atV (advance s) (cpx.single A a) ≫ (vertex q a).hom =
      (vertex p a).hom ≫ (R.step (s (l a))).app _
  clear : R.Clear F
  rises : Rises l

section
-- existence
variable (W : A ⥤ C.Obj) [W.Additive] (p : Profile)

/-- Applying an incline varying with cells defines a cell-level functor. -/
@[instance_reducible] private def carry (e : Rises l) : A ⥤ C.Obj where
  obj a := R.ob (p (l a)) (W.obj a)
  map {a b} f := if s : l a ≤ l b then
    (R.act (p (l a))).h.map (W.map f) ≫ (R.step (p.monotone s)).app _ else 0
  map_id a := by
    rw [dite_eq_left le_rfl,W.map_id,CategoryTheory.Functor.map_id,R.refl]
    exact Category.id_comp _
  map_comp {a b c} f g := by
    by_cases ab : l a ≤ l b
    · by_cases bc : l b ≤ l c
      · rw [dite_eq_left (ab.trans bc),dite_eq_left ab,dite_eq_left bc]
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          ← NatTrans.naturality_assoc]
        rw [← R.trans (p.monotone ab) (p.monotone bc)]
        rfl
      · have : g = 0 := by by_contra h; exact bc (e g h)
        subst g
        simp [bc]
    · have : f = 0 := by by_contra h; exact ab (e f h)
      subst f
      simp [ab]

omit [Linear ℚ A] in
private theorem carry_arrows (e : Rises l) {a b} (f : a ⟶ b) (s : l a ≤ l b) :
    (carry R l W p e).map f =
      (R.act (p (l a))).h.map (W.map f) ≫ (R.step (p.monotone s)).app _ :=
  dite_eq_left s

private local instance carry_additive (e : Rises l) : (carry R l W p e).Additive where
  map_add {a b} f g := by
    by_cases s : l a ≤ l b
    · rw [carry_arrows _ _ _ _ _ _ s,carry_arrows _ _ _ _ _ _ s,carry_arrows _ _ _ _ _ _ s,
        Functor.map_add,Functor.map_add,Preadditive.add_comp]
    · simp [carry,s]

variable {p}
private def toHigher {q : Profile} (e : Rises l) (s : p ≤ q) :
    carry R l W p e ⟶ carry R l W q e where
  app a := (R.step (s (l a))).app _
  naturality {a b} f := by
    by_cases t : l a ≤ l b
    · rw [carry_arrows _ _ _ _ _ _ t,carry_arrows _ _ _ _ _ _ t,
        Category.assoc,← NatTrans.naturality_assoc]
      rw [← NatTrans.comp_app,← NatTrans.comp_app,R.trans,R.trans]
    · have : f = 0 := by by_contra h; exact t (e f h)
      simp [this]
end

attribute [local instance] carry_additive

variable [MoritaLaw] [Stable C]

/-- Existence by the no-negative-Ext criterion. -/
theorem roll (h : Rises l) (c : R.Clear F) : Nonempty (R.Roll l F) := by
  let W := cpx.ι A ⋙ F.h
  choose D E using fun p : Profile =>
    cpx.enhance (carry R l W p h) (fun _ _ => c _ _ _ _)
  let I p := eqToIso (E p)
  have N p q (a b) : C.NoNeg ((D p).ob (cpx.single A a)) ((D q).ob (cpx.single A b)) :=
    DGCat.NoNeg.of_iso (c _ _ _ _) ((I p).app a).symm ((I q).app b).symm
  choose M eq using fun p q (s : p ≤ q) =>
    (cpx.control C).lift (N p q) ((I p).hom ≫ toHigher R l W h s ≫ (I q).inv)
  refine ⟨⟨D,fun p a => (I p).app a,?_,fun s => M _ _ s,?_,c,h⟩⟩
  · intro p a b f t
    have k := (I p).hom.naturality f
    rw [carry_arrows _ _ _ _ _ _ t] at k
    exact k
  · intro p q s a
    change atV (M p q s) ((cpx.ι A).obj a) ≫ (I q).hom.app a = _
    erw [eq,NatTrans.comp_app,NatTrans.comp_app,Category.assoc,Category.assoc,
      Iso.inv_hom_id_app,Category.comp_id]
    rfl

namespace Roll

variable {R l F} (r : R.Roll l F)

omit [MoritaLaw] in
private theorem n (p q a b) :
    C.NoNeg ((r.diag p).ob (cpx.single A a)) ((r.diag q).ob (cpx.single A b)) :=
  (r.clear _ _ _ _).of_iso (r.vertex ..).symm (r.vertex ..).symm

theorem refl (p) : r.advance (p := p) le_rfl = 𝟙 _ := by
  refine (cpx.control C).ext (r.n _ _) (fun a => ?_)
  rw [show (cpx.ι A).obj a = cpx.single A a from rfl,atV_id]
  refine (cancel_mono (r.vertex p a).hom).1 ?_
  rw [r.advance_vertex,R.refl,Category.id_comp,NatTrans.id_app,Category.comp_id]

theorem trans {p q p'} (s : p ≤ q) (t : q ≤ p') :
    r.advance s ≫ r.advance t = r.advance (s.trans t) := by
  refine (cpx.control C).ext (r.n _ _) (fun a => ?_)
  rw [show (cpx.ι A).obj a = cpx.single A a from rfl,atV_comp]
  refine (cancel_mono (r.vertex p' a).hom).1 ?_
  rw [Category.assoc,r.advance_vertex,r.advance_vertex,
    ← Category.assoc,r.advance_vertex,Category.assoc,← NatTrans.comp_app,R.trans]

omit [MoritaLaw] [Stable C] in
theorem isIso_cell {p q} (s : p ≤ q) (a : A) (eq : p (l a) = q (l a)) :
    IsIso (atV (r.advance s) (cpx.single A a)) := by
  have k {u v} (h : u ≤ v) (e : u = v) : IsIso (R.step h) := by
    subst v; rw [R.refl]; infer_instance
  have := k (s (l a)) eq
  suffices IsIso (atV (r.advance s) (cpx.single A a) ≫ (r.vertex q a).hom) from
    IsIso.of_isIso_comp_right _ (r.vertex q a).hom
  rw [r.advance_vertex]
  infer_instance

/-- Off the cells in which a move visibly changes things, the move is an iso. -/
theorem isIso_at {p q} (s : p ≤ q) (x : (cpx A).Obj)
    (eq : ∀ i, p (l (x.cell i)) = q (l (x.cell i))) :
    IsIso (atV (r.advance s) x) := by
  let t (a : A) := p (l a) = q (l a)
  let j := (cpx.map (FullDom.inc t)).enh
  have : IsIso (preMap j (r.advance s)) := by
    refine (cpx.control C).reflects _ (fun a => ?_)
    rw [atV_preMap]
    change IsIso (atV (r.advance s) (j.ob _))
    have E : j.ob ((cpx.ι _).obj a) = cpx.single A a.val :=
      cpx.map_single (FullDom.inc t) a
    rw [E]
    exact r.isIso_cell s _ a.ok
  have : IsIso (atV (preMap j (r.advance s)) (cpx.scope t x eq)) := by
    unfold atV
    infer_instance
  rw [atV_preMap] at this
  exact this

theorem flat (t : ℚ) :
    Nonempty (r.diag (horizontal t) ≅ (R.act t).comp F) := by
  let p := horizontal t
  have N (a b) := DGCat.NoNeg.of_iso (r.n p p a b) (Iso.refl _) (r.vertex p b)
  suffices Nonempty (cpx.ι A ⋙ (r.diag p).h ≅ cpx.ι A ⋙ ((R.act t).comp F).h) by
    obtain ⟨u,_⟩ := (cpx.control C).lift_iso (G := (R.act t).comp F) N this.some
    exact ⟨u⟩
  refine ⟨NatIso.ofComponents (fun a => r.vertex p a) (fun {a b} f => ?_)⟩
  by_cases h : f = 0
  · rw [h,Functor.map_zero,Functor.map_zero,zero_comp,comp_zero]
  have k := r.natural p f (r.rises f h)
  erw [R.refl t,NatTrans.id_app,Category.comp_id] at k
  change _ = (r.vertex p a).hom ≫ ((R.act t).comp F).h.map ((cpx.ι A).map f)
  rw [DGCat.Obj.comp_h_map]
  exact k

theorem at_zero :
    Nonempty (r.diag (horizontal 0) ≅ F) := by
  refine (r.flat 0).elim fun i => ?_
  let k := R.zero.some
  have N a b := DGCat.NoNeg.of_iso (r.clear a b 0 0) (Iso.refl _) (k.app _)
  have e : ((R.act 0).comp F).h ≅ F.h := by
    rw [DGCat.Obj.comp_h]
    exact Functor.isoWhiskerLeft F.h k
  obtain ⟨u,_⟩ := (cpx.control C).lift_iso (F := (R.act 0).comp F) (G := F) N
    (Functor.isoWhiskerLeft (cpx.ι A) e)
  exact ⟨i ≪≫ u⟩

/-- Increase the entire profile by a constant. -/
def bump (p : Profile) (d : ℚ) : Profile :=
  ⟨fun i => p i + d, fun _ _ e => add_le_add_left (p.monotone e) d⟩

variable {m : Mark C} {d : ℚ}


omit [MoritaLaw] in
private theorem splice {D : Type} [Category D] (M : D ⥤ D)
    {x x' u t t' y y' u' v v' : D} {f : x ⟶ x'} {g : y ⟶ y'}
    {a : x ⟶ t} {b : x' ⟶ t'} {c : y ⟶ v} {d : y' ⟶ v'}
    {r : t ⟶ u} {s : u ⟶ t'} {r' : v ⟶ u'} {s' : u' ⟶ v'}
    {p : M.obj t ⟶ v} {P : M.obj u ⟶ u'} {q : M.obj t' ⟶ v'}
    {i : M.obj x ⟶ y} {j : M.obj x' ⟶ y'}
    (af : f ≫ b = a ≫ r ≫ s) (ag : g ≫ d = c ≫ r' ≫ s')
    (ai : i ≫ c = M.map a ≫ p) (aj : j ≫ d = M.map b ≫ q)
    (ar : M.map r ≫ P = p ≫ r') (as' : M.map s ≫ q = P ≫ s')
    (mono : Mono d) :
    M.map f ≫ j = i ≫ g := by
  apply (cancel_mono d).1
  rw [Category.assoc, Category.assoc i, ag, ← Category.assoc i, ai,
    aj, ← Category.assoc, ← M.map_comp, af, M.map_comp, M.map_comp,
    Category.assoc, Category.assoc, as', ← Category.assoc _ P, ar,
    Category.assoc,Category.assoc]

theorem after (v : R.After m d) (p : Profile) (s : p ≤ bump p d) :
    ∃ i : m.T.comp (r.diag p) ≅ r.diag (bump p d),
      m.on (r.diag p) ≫ i.hom = r.advance s := by
  let q := bump p d
  obtain ⟨h, w, ws, wn⟩ := v
  let X := m.T.comp (r.diag p)
  let Y := r.diag q
  let e (a) : X.ob (cpx.single A a) ≅ Y.ob (cpx.single A a) :=
    m.h.mapIso (r.vertex p a) ≪≫ (w (p (l a))).app _ ≪≫ (r.vertex q a).symm
  have E a :
      (e a).hom ≫ (r.vertex q a).hom =
        m.h.map (r.vertex p a).hom ≫ (w _).hom.app _ := by
    dsimp only [e,Iso.trans_hom,Iso.symm_hom]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have N a b :=
    DGCat.NoNeg.of_iso (r.n q q a b) (e a).symm (Iso.refl _)
  have H {a b} (f : a ⟶ b) :
      X.h.map ((cpx.ι A).map f) ≫ (e b).hom = (e a).hom ≫ Y.h.map ((cpx.ι A).map f) := by
    by_cases nz : f = 0
    · rw [nz]; simp
    let z := r.rises f nz
    dsimp only [X,Y]
    rw [DGCat.Obj.comp_h_map]
    exact splice m.h (r.natural p f z) (r.natural q f z) (E a) (E b)
      ((w _).hom.naturality _) (wn _ _ _ _) (inferInstance)
  obtain ⟨i, ie⟩ := (cpx.control C).lift_iso (F := X) (G := Y) N
    (NatIso.ofComponents e (fun f => H f))
  refine ⟨i, (cpx.control C).ext (r.n p q) (fun a => ?_)⟩
  rw [atV_comp,m.atV_on,ie]
  change m.arrow _ ≫ (e a).hom = atV (r.advance s) (cpx.single A a)
  refine (cancel_mono (r.vertex q a).hom).1 ?_
  erw [Category.assoc,E, ← m.naturality_assoc,ws,r.advance_vertex]
  rfl

/-- Descent of a paid null relation. In the moved diagram the mark itself
kills it, as soon as its step covers the variation in profile. -/
theorem kill (v : R.After m d) (p : Profile) (x : (cpx A).Obj)
    (z : IsZero (F.ob x)) (t : ℚ)
    (lo : ∀ i, p (l (x.cell i)) ≤ t)
    (hi : ∀ i, t ≤ p (l (x.cell i)) + d) :
    m.arrow ((r.diag p).ob x) = 0 := by
  have d0 := v.choose
  let q := bump p d
  have s : p ≤ q := fun _ => le_add_of_nonneg_right d0
  obtain ⟨i, ie⟩ := r.after v p s
  suffices k : atV (r.advance s) x = 0 by
    rw [← ie, atV_comp, Mark.atV_on] at k
    apply (cancel_mono (isoV i x).hom).1
    rw [zero_comp]
    exact k
  let showT := horizontal t
  have hx : IsZero ((r.diag showT).ob x) :=
    ((R.act t).h.map_isZero z).of_iso (isoV (r.flat t).some x)
  let maxT (p : Profile) : Profile :=
    ⟨fun j => max t (p j),fun _ _ s => max_le_max le_rfl (p.monotone s)⟩
  let c := maxT p
  have xc : IsZero ((r.diag c).ob x) := by
    have sc : showT ≤ c := fun _ => le_sup_left
    have := r.isIso_at sc x (fun i => (max_eq_left (lo i)).symm)
    exact hx.of_iso (asIso (atV (r.advance sc) x)).symm
  let e := maxT q
  have pc : p ≤ c := fun _ => le_sup_right
  have ce : c ≤ e := fun j => max_le_max le_rfl (s j)
  have qe : q ≤ e := fun _ => le_sup_right
  have := r.isIso_at qe x (fun i => (max_eq_right (hi i)).symm)
  apply (cancel_mono (atV (r.advance qe) x)).1
  rw [zero_comp, ← atV_comp, r.trans, ← r.trans pc ce, atV_comp, xc.eq_of_tgt (atV _ _) 0,
    zero_comp]

end Roll
end Incline
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

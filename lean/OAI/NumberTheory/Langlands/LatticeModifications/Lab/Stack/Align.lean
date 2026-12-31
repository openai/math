module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quotes
import OAI.NumberTheory.Langlands.BookUtil
public import OAI.NumberTheory.Langlands.BUP.UltraEvent

/-! # Pairs of aligned arrows -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

open DG CategoryTheory Filter Limits

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {d : ℕ}

theorem evKit [BookLaw] {B : Catalog U L} (h : B.Stock d) :
    B.bup.EventuallyExact (D := B.bup.cat.triCat) B.bup.q.h :=
  h.inPrint.valid.eventuallyExact h.inPrint.thin

namespace Link

variable {a b c : s.Link}

theorem id (a : s.Link) : a.Aligned a (𝟙 _) (𝟙 _) := by
  refine Eventually.of_forall fun i ha _ => ?_
  have m : s.pieceMap (𝟙 _) ha ha = 𝟙 _ :=
    (s.R i).speck_ext (by intro j; simp only [pieceMap_speck, BUP.speck_id]; rfl)
  erw [BUP.speck_id, m, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (Category.comp_id (a.plug ha)).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem Aligned.comp {u u' v v'} (f : a.Aligned b u v) (g : b.Aligned c u' v') :
    a.Aligned c (u ≫ u') (v ≫ v') := by
  filter_upwards [f,g,share b.x] with i f g h ha hc
  rw [BUP.speck_comp, s.pieceMap_comp _ _ ha h hc, Functor.map_comp,
    Category.assoc, g, ← Category.assoc, f, Category.assoc]
  rfl

theorem lift (a b : s.Link) (u : a.x ⟶ b.x) : ∃ v, a.Aligned b u v := by
  let p (i) (v : a.y.1 i ⟶ b.y.1 i) := ∀ ha hb,
    (s.R i).q.h.map (s.pieceMap u ha hb) ≫ b.plug hb = a.plug ha ≫ v
  apply s.N.assemble_hom (X := a.y) (Y := b.y) (p := p)
  filter_upwards [a.iso, share a.x, share b.x] with i e ha hb
  have := e ha
  let tmp := inv (a.plug ha) ≫ (s.R i).q.h.map (s.pieceMap u ha hb) ≫ b.plug hb
  refine ⟨tmp, ?_⟩
  intro _ _
  unfold tmp
  erw [IsIso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency.types false in
theorem Aligned.eq_of_eventually [BookLaw] (g : s.Good d) {u u' v v'}
    (f : a.Aligned b u v) (f' : a.Aligned b u' v')
    (e : ∀ᶠ k in W.f, s.F.speck u k = s.F.speck u' k) :
    s.N.q.h.map v = s.N.q.h.map v' := by
  apply (evKit g.nested).map_eq
  have e' := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually e)
  filter_upwards [a.iso, share a.x, share b.x, f, f', g.rows, e'] with i ha hx hy m n r e
  have w : (s.R i).q.h.map (s.pieceMap u hx hy) = (s.R i).q.h.map (s.pieceMap u' hx hy) :=
    (evKit r).map_eq (show ∀ᶠ j in (V i).f, (s.R i).speck _ j = _ from
      e.mono fun j t => by change (s.R i).speck _ j = (s.R i).speck _ j; rw [pieceMap_speck, pieceMap_speck]; exact t)
  have := ha hx
  change s.N.speck _ i = s.N.speck _ i
  erw [← cancel_epi (a.plug hx), ← m hx hy, ← n hx hy, w]

end Link

variable [BookLaw]

def Mop.flatIso (g : s.Good d) {x} (m : s.Mop x) :
    s.F.q.h.obj x ≅ s.F.q.h.obj m.y.1 where
  hom := s.F.q.h.map m.out
  inv := s.F.q.h.map m.inc
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (evKit g.flat).map_eq m.section_eq
  inv_hom_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (evKit g.flat).map_eq m.retract

module

public import OAI.NumberTheory.Langlands.Loose
public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Extending a transition to loose segments

Generic and window presentations on a segment are transported using the
generic and local functors of the transition.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

/-! ### Rebasing a subquotient -/

namespace AF.Exact

variable {C D E : Ac} [Abel C] [Abel D] [Abel E]
  {F : AF C D} (h : F.Exact) {X Y : C} {X' : D}
  (q : Sq X Y) (e : IsoA (F X) X')

def rebased : Sq X' (F Y) :=
  (Sq.epi e.inv e.inv_epic).seq (h.sq q)

theorem rebased_pull (U : Sb Y) :
    (h.rebased q e).pull (F.sub U) = F.rebase e (q.pull U) := by
  rw [rebased, Sq.seq_pull, Sq.epi_pull, ← h.sub_sq_pull, rebase, e.push_eq_pull]

theorem rebased_lo : (h.rebased q e).lo = F.rebase e q.lo := by
  simpa using h.rebased_pull q e ⊥

theorem rebased_hi : (h.rebased q e).hi = F.rebase e q.hi := by
  simpa using h.rebased_pull q e ⊤

theorem rebased_has (x y) :
    (h.rebased q e).has x y ↔ (h.sq q).has (e.inv x) y := by
  simp [rebased, Sq.seq_has]

variable {q e}

omit [Abel D] in
private theorem inv_square {A B A' B' : D} {a : IsoA A A'} {b : IsoA B B'}
    {f : Mor A B} {g : Mor A' B'} (sq : f ≫ₐ b.hom = a.hom ≫ₐ g) :
    g ≫ₐ b.inv = a.inv ≫ₐ f := by
  symm
  rw [← b.seq_hom_eq_iff, Mor.seq_assoc, sq, a.inv_hom_seq]

theorem rebased_square {Z W : C} {Z' : D} {q' : Sq Z W} {e' : IsoA (F Z) Z'}
    {f : Mor X Z} {g : Mor Y W} {f' : Mor X' Z'}
    (nat : F.map f ≫ₐ e'.hom = e.hom ≫ₐ f')
    (sq : q.Square q' f g) :
    (h.rebased q e).Square (h.rebased q' e') f' (F.map g) := by
  intro x y hx
  rw [rebased_has] at hx ⊢
  rw [← Mor.seq_apply, inv_square nat, Mor.seq_apply]
  exact h.square sq hx

theorem rebased_end (q : Sq X Y) (α : AT F F) {g : Mor X' X'}
    (nat : α.app X ≫ₐ e.hom = e.hom ≫ₐ g) :
    (h.rebased q e).Square (h.rebased q e) g (α.app Y) := by
  intro x y hx
  rw [rebased_has] at hx ⊢
  rw [← Mor.seq_apply, inv_square nat, Mor.seq_apply]
  exact h.square_app h α q hx

variable (q e)

theorem rebased_refl :
    (h.rebased (.refl X) e).Square (.refl X') (aid X') e.hom := by
  intro x y hx
  rw [rebased_has, sq_refl, Sq.refl_has] at hx
  simp [← hx]

theorem refl_rebased :
    (Sq.refl X').Square (h.rebased (.refl X) e) (aid X') e.inv := by
  intro x y hx
  rw [Sq.refl_has] at hx
  simp [rebased_has, hx]
theorem rebased_seq {G : AF D E} (k : G.Exact) {X'' : E} (f : IsoA (G X') X'') :
    k.rebased (h.rebased q e) f = (h.seq k).rebased q ((G.iso e).trans f) := by
  ext x y
  rw [rebased_has, rebased_has, rebased, k.sq_seq, k.sq_epi, h.seq_sq k, Sq.seq_has]
  simp

theorem rebased_end₂ {G : AF D E} (k : G.Exact) {X'' : E} (f : IsoA (G X') X'')
    (α : AT (F.seq G) (F.seq G)) {g : Mor X'' X''}
    (nat : α.app X ≫ₐ ((G.iso e).trans f).hom = ((G.iso e).trans f).hom ≫ₐ g) :
    (k.rebased (h.rebased q e) f).Square (k.rebased (h.rebased q e) f) g (α.app Y) := by
  rw [rebased_seq]
  exact (h.seq k).rebased_end q α nat

end AF.Exact

namespace AR.Hom.Scales

variable {I : Type} {n : I → ℝ} {R S : AR n} {F : Hom R S} (h : F.Scales 1)
  (sf : S.Flat) {p : Policy}

/-- Transport a rational segment. -/
@[instance_reducible]
def segment (s : R.Segment p) : S.Segment p :=
  .make (h.gen.exact.rebased s.q (F.genIso s.x))
    (by
      rw [h.gen.exact.rebased_lo, h.gen.exact.rebased_hi, ← genSub_eq, ← genSub_eq]
      have fin u (hu : R.d s.x u ≠ ⊥) : S.d _ (F.genSub u) ≠ ⊥ :=
        ((bot_lt_iff_ne_bot.mpr hu).trans_le (h.d_le _)).ne'
      have flat u (hu : R.d s.x u = 0) : S.d _ (F.genSub u) = 0 :=
        (sf.d_nonpos ..).antisymm (hu ▸ h.d_le _)
      exact ⟨fin _ s.ok.lo, fin _ s.ok.hi,
        fun hp => flat _ (s.ok.lo_zero hp), fun hp => flat _ (s.ok.hi_zero hp)⟩)
    (w := fun v => Win.map (F.loc v) (s.w v))
    (fun v =>
      { seg := fun a b => (h.loc v).exact.rebased ((s.slice v).seg a b) (F.winIso v s.x a b)
        square := fun ha hb =>
          (h.loc v).exact.rebased_square (F.winIso_ch _ _ ha hb) ((s.slice v).square ha hb) })
    (fun v a b => by
      dsimp only
      rw [AF.Exact.rebased_lo, AF.Exact.rebased_lo, ← winSub_eq, ← genSub_eq, s.lo, h.sp])
    (fun v a b => by
      dsimp only
      rw [AF.Exact.rebased_hi, AF.Exact.rebased_hi, ← winSub_eq, ← genSub_eq, s.hi, h.sp])

theorem segment_pull (s : R.Segment p) (U : Sb s.g) :
    (h.segment sf s).q.pull (F.gen.sub U) = F.genSub (s.q.pull U) :=
  h.gen.exact.rebased_pull ..

theorem segment_pull_win (s : R.Segment p) (v : I) {a b : ℝ} (U : Sb (s.w v a b)) :
    (((h.segment sf s).slice v).seg a b).pull ((F.loc v).sub U) =
      F.winSub v (((s.slice v).seg a b).pull U) :=
  (h.loc v).exact.rebased_pull ..

variable (p)

/-- Action on loose systems. -/
@[instance_reducible]
def loose : Hom (R.loose p) (S.loose p) where
  row := {
    obj s := (h.segment sf s.segment).row
    map f := looseMor
      (F.row.map ((R.outer p).map f))
      (F.gen.map ((R.loose p).gen.map f))
      (fun v => (Win.map (F.loc v)).map (((R.loose p).win v).map f))
      (h.gen.exact.rebased_square (F.genIso_nat _) (square f))
      (fun v a b => (h.loc v).exact.rebased_square (F.winIso_nat _ _ _ _) (win_square f v a b))
    map_aid _ := S.outer_faithful p (F.row.map_aid _)
    map_seq _ _ := S.outer_faithful p (F.row.map_seq _ _)
    map_add _ _ := S.outer_faithful p (F.row.map_add _ _)
  }
  gen := F.gen
  loc := F.loc
  gi := .refl _
  wi _ := .refl _

theorem loose_genSub {s : (R.loose p).C} (U : Sb ((R.loose p).gen s)) :
    (h.loose sf p).genSub U = F.gen.sub U :=
  Mor.aid_push _

theorem loose_winSub {s : (R.loose p).C} (v : I) {a b} (U : Sb ((R.loose p).win v s a b)) :
    (h.loose sf p).winSub v U = (F.loc v).sub U :=
  Mor.aid_push _

theorem loose_scales (hp : p ≠ .all) : (h.loose sf p).Scales 1 where
  gen := h.gen
  loc := h.loc
  sp v {s} U a b := by
    rw [loose_winSub, loose_genSub]
    let t := h.segment sf s.segment
    apply ((t.slice v).seg a b).pull_injective
    change _ = ((t.slice v).seg a b).pull (t.sp v (F.gen.sub U) a b)
    rw [Segment.pull_sp, segment_pull, segment_pull_win, ← h.sp,
      ← s.segment.pull_sp]; rfl
  mul_d_le U := by
    rw [R.loose_d p hp, S.loose_d p hp, loose_genSub]
    exact (h.mul_d_le _).trans_eq (congrArg (S.d _) (h.segment_pull sf _ U).symm)

theorem loose_clocks {a : R.Stationary} {b : S.Stationary} (hc : F.Clocks a b) :
    (h.loose sf p).Clocks (a.loose p) (b.loose p) := by
  intro v s z l r U
  rw [loose_winSub, loose_winSub]
  let t := h.segment sf s.segment
  change (F.loc v).sub ((s.segment.clock a v).move z U) =
    (t.clock b v).move z ((F.loc v).sub U)
  apply ((t.slice v).seg _ _).pull_injective
  rw [t.pull_move, segment_pull_win, segment_pull_win, s.segment.pull_move, hc]
  rfl

/-- Compatibility on whole segments. -/
@[instance_reducible]
def looseIso (rf : R.Flat) (X : R.C) :
    IsoA ((h.loose sf p).row (R.includeWhole p (fun _ => rf.d_top) X))
      (S.includeWhole p (fun _ => sf.d_top) (F.row X)) where
  hom := looseMor (aid _) (F.genIso X).hom (fun v => ((F.wi v).app X).hom)
    (by rw [AF.map_aid]; exact h.gen.exact.rebased_refl _)
    (fun v _ _ => by rw [AF.map_aid]; exact (h.loc v).exact.rebased_refl _)
  inv := looseMor (aid _) (F.genIso X).inv (fun v => ((F.wi v).app X).inv)
    (by rw [AF.map_aid]; exact h.gen.exact.refl_rebased _)
    (fun v _ _ => by rw [AF.map_aid]; exact (h.loc v).exact.refl_rebased _)
  hom_inv := S.outer_faithful p (Mor.aid_seq (aid _))
  inv_hom := S.outer_faithful p (Mor.aid_seq (aid _))

@[instance_reducible]
def endCell (c : F.Cell F) : (h.loose sf p).Cell (h.loose sf p) where
  row := {
    app s := looseMor
      (c.row.app s.segment.x)
      (c.gen.app s.segment.g)
      (fun v => (Win.mapAT (c.loc v)).app (s.segment.w v))
      (h.gen.exact.rebased_end _ c.gen (c.genIso_sq _))
      (fun v _ _ => (h.loc v).exact.rebased_end _ (c.loc v) (c.winIso_sq ..))
    natural f := S.outer_faithful p (c.row.natural ((R.outer p).map f))
  }
  gen := c.gen
  loc := c.loc
  gen_sq _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  loc_sq _ _ _ _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm

variable {T : AR n} {G : Hom S T} (k : G.Scales 1) (tf : T.Flat)

private theorem seq_aux {C D : Ac} (J : AF C D) {x} (y : Mor (J x) (J x)) :
    y ≫ₐ J.map (aid _) ≫ₐ aid _ = (J.map (aid _) ≫ₐ aid _) ≫ₐ y := by simp

/-- Similar for an endocell of two successive transitions. -/
@[instance_reducible]
def endCell₂ (c : (F.seq G).Cell (F.seq G)) :
    ((h.loose sf p).seq (k.loose tf p)).Cell ((h.loose sf p).seq (k.loose tf p)) where
  row := {
    app s := looseMor
      (c.row.app s.segment.x)
      (c.gen.app s.segment.g)
      (fun v => (Win.mapAT (c.loc v)).app (s.segment.w v))
      (h.gen.exact.rebased_end₂ s.segment.q (F.genIso _) k.gen.exact (G.genIso _)
        c.gen (c.genIso_sq _))
      (fun v a b => (h.loc v).exact.rebased_end₂ _ (F.winIso v _ a b)
        (k.loc v).exact (G.winIso v _ a b) (c.loc v) (c.winIso_sq ..))
    natural f := T.outer_faithful p (c.row.natural ((R.outer p).map f))
  }
  gen := c.gen
  loc := c.loc
  gen_sq _ := by exact seq_aux G.gen _
  loc_sq v _ _ _ := by exact seq_aux (G.loc v) _

end AR.Hom.Scales
end OAI.NumberTheory.Langlands

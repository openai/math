module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Free cuts

In a rich, powered eye the cuts with freely mobile column representatives are
exactly those cuts which, on all cylinders, are stable under all active operations
in the cylinder slot. Indeed to move a column, we only need to realize a tiny
modification of stores, which is inner; and the inner adjustments are absorbed
by the stability hypothesis. For the converse, to establish any given stability
inequality, just choose a column away from the support of the operation.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free

open scoped Ac

variable {B : Bench} {p : Lamp B} {X Y Z P Q : B.N}
variable (h : p.eye.Rich) (w : p.eye.Power)
variable {A A' : p.Cut X} {D D' : p.Cut Y}

include h

theorem covered (A : p.Cut X) : ∃ f : B.Arr X X, (p.eye.map f).range = A := by
  obtain ⟨g,hg⟩ := h.columns A A.incl
  obtain ⟨f,hf⟩ := h.onto (g ≫ₐ A.incl)
  exact ⟨f, by rw [hf,hg,A.range_incl]⟩

include w

private theorem wr_eq (A : p.Cut X) (Y : B.N) : p.wr A Y = w.cyl Y A := by
  classical
  let r := covered h A
  rw [Lamp.wr, dite_eq_left r]
  conv => rhs; arg 3; rw [← r.choose_spec, ← Mor.push_top]
  rw [w.cyl_push, w.cyl_top, Mor.push_top, p.eye.map_wr]

omit h in
private theorem cyl_range (f : Mor (p.eval X) (p.eval Y)) (Z) :
    w.cyl Z f.range = (p.eye.active.wr f Z).range := by
  rw [← Mor.push_top, w.cyl_push, w.cyl_top, Mor.push_top]

private theorem of_unit
    (ha : ∀ u : Mor (p.eval (tUnit B.N)) (p.eval (tUnit B.N)),
      (p.eye.active.wl X u).push (w.cyl _ A) ≤ w.cyl _ A) :
    p.Free A := by
  intro r hr
  obtain ⟨m,hm⟩ := hr
  obtain ⟨f,rfl⟩ := covered h A
  refine ⟨B.s.move m f, ?_, (B.s.supports_move m f).mono hm⟩
  obtain ⟨s,hs,hf⟩ := B.s.exists_tiny f
  obtain ⟨k,-,-,-,hkm,hk⟩ := B.S.extend m hs
  obtain ⟨u,-,hu⟩ := p.eye.store.inner (hs.sup (hs.act m)) hk
  let a := p.eye.active.wlIso X u
  have fix : (p.eye.active.wl X u.hom).push (w.cyl _ (p.eye.map f).range) =
      w.cyl _ (p.eye.map f).range := by
    refine le_antisymm (ha _) ?_
    have t : a.inv.push _ ≤ _ := ha u.inv
    simpa only [← Mor.seq_push,a.inv_hom,Mor.aid_push] using! a.hom.push_mono t
  have ep : (p.eye.active.wl X u.hom).range = ⊤ := a.hom_epic.range
  rw [cyl_range, ← Mor.range_seq, hu, Mor.range_seq, ep, Mor.push_top,
    ← p.eye.map_move, ← cyl_range w, ← cyl_range w] at fix
  rw [← hf hkm]
  simpa only [w.cyl_unit] using
    congrArg (p.eval.map (tRUnit X).hom).push fix

omit h in
private theorem closed (ha : p.Free A) (g : Mor (p.eval Y) (p.eval Z)) :
    (p.eye.active.wl X g).push (w.cyl Y A) ≤ w.cyl Z A := by
  obtain ⟨r,hr,hg⟩ := p.eye.store.exists_tiny g
  obtain ⟨f,rfl,hf⟩ := ha _ (B.S.bank_top.sdiff hr)
  rw [cyl_range,cyl_range, ← Mor.range_seq,
    ((p.eye.supports_map hf).commute hg disjoint_sdiff_self_left).eq, Mor.range_seq]
  exact Mor.push_le_range ..

theorem wl (ha : p.Free A) (g : Mor (p.eval Y) (p.eval Z)) :
    (p.eye.active.wl X g).push (p.wr A Y) ≤ p.wr A Z := by
  rw [wr_eq h w, wr_eq h w]
  exact closed w ha g

theorem iff_wl :
    p.Free A ↔ ∀ {Y Z} (g : Mor (p.eval Y) (p.eval Z)),
      (p.eye.active.wl X g).push (p.wr A Y) ≤ p.wr A Z := by
  refine ⟨fun ha => wl h w ha, fun hc => of_unit h w fun u => ?_⟩
  rw [← wr_eq h w]
  exact hc u

theorem top : p.Free (⊤ : p.Cut X) :=
  of_unit h w fun _ => by rw [w.cyl_top]; exact le_top

theorem bot : p.Free (⊥ : p.Cut X) :=
  of_unit h w fun _ => by rw [w.cyl_bot, Mor.push_bot]

theorem sup (ha : p.Free A) (ha' : p.Free A') : p.Free (A ⊔ A') := by
  apply of_unit h w
  intro u
  rw [w.cyl_sup,Mor.push_sup]
  exact sup_le_sup (closed w ha u) (closed w ha' u)

theorem inf (ha : p.Free A) (ha' : p.Free A') : p.Free (A ⊓ A') := by
  apply of_unit h w
  intro u
  rw [w.cyl_inf]
  exact le_inf ((Mor.push_mono _ inf_le_left).trans (closed w ha u))
    ((Mor.push_mono _ inf_le_right).trans (closed w ha' u))

theorem push_commute (ha : p.Free A) (f : Mor (p.eval X) (p.eval Y))
    (hf : ∀ u : Mor (p.eval (tUnit B.N)) (p.eval (tUnit B.N)), p.eye.active.Commute f u) :
    p.Free (f.push A) := by
  apply of_unit h w
  intro u
  rw [w.cyl_push, ← Mor.seq_push, (hf u).eq, Mor.seq_push]
  exact Mor.push_mono _ (closed w ha u)

theorem pull_commute (hd : p.Free D) (f : Mor (p.eval X) (p.eval Y))
    (hf : ∀ u : Mor (p.eval (tUnit B.N)) (p.eval (tUnit B.N)), p.eye.active.Commute f u) :
    p.Free (f.pull D) := by
  apply of_unit h w
  intro u
  rw [w.cyl_pull, ← Mor.push_le_iff, ← Mor.seq_push, ← (hf u).eq, Mor.seq_push, Mor.push_pull]
  exact (Mor.push_mono _ inf_le_left).trans (closed w hd u)

theorem push (ha : p.Free A) (f : Mor X Y) : p.Free ((p.eval.map f).push A) :=
  push_commute h w ha _ fun _ => .passive_left ..

theorem pull (hd : p.Free D) (f : Mor X Y) : p.Free ((p.eval.map f).pull D) :=
  pull_commute h w hd _ fun _ => .passive_left ..

variable {a : Scalar p.C}

omit h w in
private theorem compat (c : p.Compatible a) (X) (g : Mor (p.eval Y) (p.eval Z)) :
    p.eye.active.Commute (a.app (p.eval X)) g := by
  unfold Active.Commute
  rw [← c, ← c]
  exact (a.natural _).symm

theorem push_scalar (ha : p.Free A) (c : p.Compatible a) :
    p.Free ((a.app (p.eval X)).push A) :=
  push_commute h w ha _ (compat c X)

theorem pull_scalar (ha : p.Free A) (c : p.Compatible a) :
    p.Free ((a.app (p.eval X)).pull A) :=
  pull_commute h w ha _ (compat c X)

theorem range_scalar (c : p.Compatible a) (X) : p.Free (a.app (p.eval X)).range := by
  rw [← Mor.push_top]
  exact push_scalar h w (top h w) c

theorem deep (c : p.Compatible p.τ) (X) : p.Free (p.deep (p.eval X)) :=
  range_scalar h w c X

theorem wr_range (f : Mor (p.eval X) (p.eval Y)) (Z) :
    p.wr f.range Z = (p.eye.active.wr f Z).range := by rw [wr_eq h w,cyl_range]

theorem wr (ha : p.Free A) (Y : B.N) : p.Free (p.wr A Y) := by
  intro r hr
  obtain ⟨f,rfl,hf⟩ := ha r hr
  exact ⟨_, by rw [p.eye.map_wr,wr_range h w], hf.wr Y⟩

theorem square (f : Mor (p.eval X) (p.eval X)) (g : Mor (p.eval P) (p.eval Z))
    (c : p.eye.active.Commute f g) :
    (p.eye.active.wl X g).push (p.wr f.range P) =
      (p.eye.active.wr f Z).push
        ((p.eval.map (tBraid X Z).inv).push (p.wr g.range X)) := by
  have b : (p.eval.map (tBraid X P).hom).range = ⊤ := (p.eval.iso _).hom_epic.range
  rw [wr_range h w, ← Mor.range_seq, c.eq, Mor.range_seq, Active.wl,
    ← Mor.seq_assoc, Mor.range_seq,Mor.range_seq,b,Mor.push_top,wr_range h w]

private theorem wr_mono (e : D ≤ D') (X) : p.wr D X ≤ p.wr D' X := by
  rw [wr_eq h w, wr_eq h w, ← sup_eq_right, ← w.cyl_sup, sup_eq_right.mpr e]

theorem column_mono (ha : p.Free A)
    {f : Mor (p.eval P) (p.eval Y)} {g : Mor (p.eval Q) (p.eval Y)}
    (e : f.range ≤ g.range) :
    (p.eye.active.wl X f).push (p.wr A P) ≤ (p.eye.active.wl X g).push (p.wr A Q) := by
  obtain ⟨r,hr,hf⟩ := p.eye.store.exists_tiny f
  obtain ⟨s,hs,hg⟩ := p.eye.store.exists_tiny g
  obtain ⟨a,rfl,ha'⟩ := ha _ (B.S.bank_top.sdiff (hr.sup hs))
  have hh := p.eye.supports_map ha'
  rw [square h w _ _ (hh.commute (hf.mono le_sup_left) disjoint_sdiff_self_left),
    square h w _ _ (hh.commute (hg.mono le_sup_right) disjoint_sdiff_self_left)]
  exact Mor.push_mono _ (Mor.push_mono _ (wr_mono h w e X))

omit w in
theorem rectangle_def (A : p.Cut X) (D : p.Cut Y) :
    ∃ g : Mor (p.eval Y) (p.eval Y), g.range = D ∧
      p.rectangle A D = (p.eye.active.wl X g).push (p.wr A Y) := by
  let ex := covered h D
  exact ⟨_,ex.choose_spec,by rw [rectangle,dite_eq_left ex,p.eye.map_wl]⟩

theorem rectangle_range (ha : p.Free A) (g : Mor (p.eval Z) (p.eval Y)) :
    p.rectangle A g.range = (p.eye.active.wl X g).push (p.wr A Z) := by
  obtain ⟨f,hf,e⟩ := rectangle_def h A g.range
  rw [e]
  exact le_antisymm (column_mono h w ha hf.le) (column_mono h w ha hf.ge)

theorem rectangle_mono (ha : p.Free A) (e : D ≤ D') :
    p.rectangle A D ≤ p.rectangle A D' := by
  obtain ⟨f,rfl,hf⟩ := rectangle_def h A D
  obtain ⟨g,rfl,hg⟩ := rectangle_def h A D'
  rw [hf,hg]
  exact column_mono h w ha e

theorem rectangle_assoc (ha : p.Free A) (D : p.Cut Y) (Z) :
    (p.eval.map (tAssoc X Y Z).hom).push (p.wr (p.rectangle A D) Z) =
      p.rectangle A (p.wr D Z) := by
  obtain ⟨g,rfl,hg⟩ := rectangle_def h A D
  rw [hg, wr_eq h w, wr_eq h w, w.cyl_push, ← Mor.seq_push,
    p.eye.active.w_assoc, Mor.seq_push, w.cyl_assoc, wr_range h w,
    rectangle_range h w ha, wr_eq h w]

theorem rectangle (ha : p.Free A) (hd : p.Free D) : p.Free (p.rectangle A D) := by
  intro r hr
  obtain ⟨f,e,hf⟩ := wr h w ha Y r hr
  obtain ⟨g,rfl,hg⟩ := hd r hr
  exact ⟨_, by rw [p.eye.map_seq,p.eye.map_wl,Mor.range_seq,e,
    rectangle_range h w ha], hf.seq (hg.wl X)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free

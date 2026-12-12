module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Literal
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PresentationComplexity

/-!
# Semantics of the operations

And `Strict`/`Good` characterized by literal presentations.

Adapted from PeriodBounds.OperatorBounds.AmbientSpaces, PeriodBounds.OperatorBounds.Admissibility;
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter Topology

variable {ι : Type} (C : PriceSystem ι) {d e : Bulk ι} {X Y : Frame ι}
  {p p' : ∀ i, Tablet (X i)} {q : ∀ i, Tablet (Y i)}

namespace Tray

variable (t : Tray C.mood d X p) (t' : Tray C.mood d X p') (u : Tray C.mood d Y q)

lemma strict : (t.lat C).Strict := t.scroll.strict C

lemma good_lat (h : ∀ i, (p i).clay.Thin) : (t.lat C).Good := (t.good h).lat C

include t in
lemma dim : Cap C.U (fun i => X.dim i / d i) := t.scroll.dim

variable [Hot]

lemma lat_realize {s} (h : FitsInk C.mood (fun i => (p i).clay) s)
    (r : Scroll C.mood d X) (e : ∀ i, (p i).pack (s i) = r.pp i) :
    t.lat C = r.lat C := by
  rw [← t.lat_pack C h, show t.pack h = r from Scroll.ext e]

lemma lat_single (g : BoundedGenerator C.mood d X) :
    (single g).lat C = g.scroll.lat C :=
  lat_realize C _ (FitsClay.solo g) _ (fun i => Tablet.single_pack (g.gen i))

lemma lat_frame {c} (h : FitsClay C.mood d c) {s} (a : FitsInk C.mood c s) :
    (frame h).lat C = (h.stack a).scroll.lat C :=
  lat_realize C _ a _ (fun _ => Tablet.frame_pack _ _)

lemma lat_rescale (s : C.Fits d e) :
    (t.rescale s).lat C = (t.lat C).rescale s :=
  Scroll.lat_rescale C t.scroll s

lemma lat_reindex (Y g) :
    (t.reindex Y g).lat C = (t.lat C).reindex Y g :=
  Scroll.lat_reindex C t.scroll Y g

lemma lat_fiber {p} (t : Tray C.mood d (X.sum Y) p) :
    t.fiber.lat C = (t.lat C).pull Y _ (fun _ => .inr ..) :=
  Scroll.lat_fiber C t.scroll

lemma lat_push (Y M h k) :
    (t.push Y M h k).lat C = (t.lat C).push Y M h :=
  Eq.trans (lat_realize C (t.push Y M h k) t.clay.std _ (fun i => (p i).push_pack ..))
    (Scroll.lat_push C t.scroll Y M h k)

lemma lat_pull (X M h k) :
    (u.pull X M h k).lat C = (u.lat C).pull X M h :=
  Eq.trans (lat_realize C (u.pull X M h k) u.clay.std _ (fun i => (q i).pull_pack ..))
    (Scroll.lat_pull C u.scroll X M h k)

lemma lat_prod_pack (v : Tray C.mood e Y q) {s r}
    (a : FitsInk C.mood (fun i => (p i).clay) s)
    (b : FitsInk C.mood (fun i => (q i).clay) r) :
    (t.prod v).lat C = ((t.pack a).prod (v.pack b)).lat C :=
  lat_realize C _ (a.pair b) _ (fun i => (p i).prod_pack (q i) ..)

lemma lat_prod (v : Tray C.mood e Y q) :
    (t.prod v).lat C = (t.scroll.prod v.scroll).lat C :=
  t.lat_prod_pack C v t.clay.std v.clay.std

lemma lat_sum :
    (t.sum u).lat C = (t.lat C).sum (u.lat C) :=
  Eq.trans (lat_realize C _ (t.sumInk u t.clay.std u.clay.std) _
    (fun i => (p i).sum_pack (q i) ..))
    (Scroll.lat_sum C t.scroll u.scroll)

lemma lat_merge (M k) :
    (t.merge u M k).lat C = (t.lat C).merge (u.lat C) M := by
  rw [AmbientLattice.merge, ← lat_sum]
  exact lat_push C (t.sum u) _ _ _ (fun i => .cols (k i) .one)

lemma lat_guardAlong (M k) :
    (t.guardAlong u M k).lat C = (t.lat C).guardAlong (u.lat C) M := by
  rw [AmbientLattice.guardAlong, ← lat_sum, ← lat_pull C _ _ _ _ (fun i => .rows .one (k i))]
  exact lat_eq_of_sol C _ _ (.of_forall fun i => ⟨rfl,heq_of_eq
    (funext fun _ => funext fun _ => propext (Tablet.guard_pull _ _ _ (k i) _ _))⟩)

lemma lat_join : (t.join t').lat C = t.lat C ⊔ t'.lat C :=
  (lat_merge C t t' 1 .one).trans (AmbientLattice.merge_one ..)

lemma lat_meet : (t.meet t').lat C = t.lat C ⊓ t'.lat C :=
  (lat_guardAlong C t t' 1 .one).trans (AmbientLattice.guardAlong_one ..)

lemma lat_scale (v : ι → ℂ) (h k) {s : ℝ}
    (hs : Tendsto (fun i => C.t i * Real.log (C.v (v i))) C.U (𝓝 s)) :
    (t.scale v h k).lat C = shift (t.lat C) s := by
  rw [← AmbientLattice.push_cash (t.lat C) (t.dim C) v h hs]
  exact lat_push C t _ _ _ (fun i => .csmul (k i) .one)

lemma lat_move {A B : Safe C.mood} {p} (t : Tray C.mood A.bulk A p) (g : Twist A B) :
    ((t.rescale (Pace.fits_of_eq g.bulk_eq)).push _ g.mat g.surj g.field).lat C =
      g.move C (t.lat C) := by
  rw [Twist.move, ← lat_rescale]
  exact lat_push C _ _ _ _ g.field

end Tray

variable [Hot]

theorem strict_iff (x : AmbientLattice C d X) :
    x.Strict ↔ ∃ p, ∃ t : Tray C.mood d X p, t.lat C = x := by
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨p,t,s,h,rfl⟩ := expand q
    exact ⟨_, t, (t.lat_pack C h).symm⟩
  · rintro ⟨p,t,rfl⟩
    exact t.strict C

theorem good_iff (x : AmbientLattice C d X) :
    x.Good ↔ ∃ p, ∃ t : Tray C.mood d X p, (∀ i, (p i).clay.Thin) ∧ t.lat C = x := by
  constructor
  · rintro ⟨q,g,rfl⟩
    obtain ⟨p,t,s,h,thin,rfl⟩ := expand_good g
    exact ⟨_, t, thin, (t.lat_pack C h).symm⟩
  · rintro ⟨p,t,g,rfl⟩
    exact t.good_lat C g

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

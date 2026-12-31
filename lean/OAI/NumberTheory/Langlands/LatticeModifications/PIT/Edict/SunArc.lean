module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Flex

/-!
# Whisking scalar

If the scalar shot is invertible under one whisker (with price yaw `d`,
as stipulated by the pulse), then scalar glimmer gives an invertible
return arc from a packet tilted down.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory Program

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {e : Edict M D ι}

variable {c : Sun M}

private lemma conjugate (c : Sun M) (p : Batch M.N) :
    (Rib.right p).inv.seq ((c.shot.wl p).seq (Rib.right p).hom) = c.glimmer p := by
  rw [← c.glimmer_unit, c.wl_glimmer, c.glimmer_nat, Rib.inv_hom_seq]

/-- The optional killing order kills the ordinary glimmer endomorphism. -/
lemma arrow_glimmer_zero (h : e.Basic)
    (k : e.program.Go true e.unit.val e.unit.val c.shot)
    (p : e.Packet) :
    e.program.arrow p p (c.glimmer _) = 0 := by
  apply e.program.arrow_zero
  rw [← conjugate]
  have d := e.compatible_symm (unit_compatible p)
  have t := Loom.right h.good p.val
  exact Go.seq d t.2 (Go.seq d (Go.wl e.unit.ok e.unit.ok p.ok k) t.1)

structure LitArc (c : Sun M) (e : Edict M D ι) (d : D) : Prop where
  basic : e.Basic
  eff : e.head.eff d
  shot : e.program.Go false e.unit.val (e.pure d).val c.shot

namespace LitArc

variable {d : D} (h : LitArc c e d)

include h

private lemma pair_out (p : e.Packet) :
    e.loom.Pass ((e.lean p (-d)).val * (e.pure d).val) p.val (Rib.right _) := by
  refine Loom.pass h.basic.good ?_ (Rib.guarded_right h.basic.good _)
  change p.val.tag + Entry.pure (-d) + Entry.pure d = p.val.tag
  rw [add_assoc]
  have z : Entry.pure (-d) + Entry.pure d = (0 : Entry I D) := by
    ext <;> simp [Entry.pure]
  rw [z, add_zero]

lemma arc_go (p : e.Packet) :
    e.program.Go false (e.lean p (-d)).val p.val (c.glimmer p.val.box) := by
  let q := e.lean p (-d)
  rw [← conjugate]
  exact Go.seq (e.compatible_symm (unit_compatible q)) (Loom.right h.basic.good q.val).2
    (Go.seq (e.compatible_symm (e.pure_compatible d q))
      (Go.wl e.unit.ok (e.pure d).ok q.ok h.shot) (h.pair_out p).1)

/-- The return arc. -/
def ray : h.basic.leans.wind (-d) ⟶ 𝟭 _ where
  app p := e.program.arrow (e.lean p (-d)) p (c.glimmer _)
  naturality p q f := by
    rw [← e.program.arrow_rep f, h.basic.leans.wind_arrow _ (e.program.go_rep f),
      Functor.id_map]
    exact arrow_square (h.basic.leans.go _ (e.program.go_rep f)) (e.program.go_rep f)
      (h.arc_go _) (h.arc_go _) (same_eq (c.glimmer_nat _).symm)

lemma ray_comp (p : e.Packet) :
    (h.basic.leans.fly h.eff).app p ≫ h.ray.app p = e.program.arrow p p (c.glimmer _) := by
  have k := e.program.arrow_comp (p := p) (q := e.lean p (-d)) (r := p)
    (h.basic.leans.slide h.eff) (h.arc_go p)
  rw [MX.id_seq] at k
  exact k

lemma endo_go (p : e.Packet) :
    e.program.Go false p.val p.val (c.glimmer p.val.box) := by
  have k := Go.seq (e.lean p (-d)).ok (h.basic.leans.slide h.eff) (h.arc_go p)
  rw [MX.id_seq] at k
  exact k

lemma iso_ray {T : Type*} [Category* T] (F : e.Packet ⥤ T)
    (shot : ∀ (x : e.Packet) (s : Compatible x e.unit) (t : Compatible x (e.pure d)),
      IsIso (F.map (whisk s t (e.program.arrow e.unit (e.pure d) c.shot))))
    (p : e.Packet) : IsIso (F.map (h.ray.app p)) := by
  let q := e.lean p (-d)
  have s := e.compatible_symm (unit_compatible q)
  have t := e.compatible_symm (e.pure_compatible d q)
  have i := Loom.right h.basic.good q.val
  have j := h.pair_out p
  let a : pair s ≅ q := Loom.Pass.iso i
  let b : pair t ≅ p := Loom.Pass.iso j
  let u := whisk s t (e.program.arrow e.unit (e.pure d) c.shot)
  have k : e.program.Go false (pair s).val (pair t).val (c.shot.wl q.val.box) :=
    Go.wl e.unit.ok (e.pure d).ok q.ok h.shot
  have eq : a.inv ≫ u ≫ b.hom = e.program.arrow q p (c.glimmer _) := by
    dsimp only [u]
    rw [whisk_arrow _ _ h.shot]
    refine (congrArg (a.inv ≫ ·) (e.program.arrow_comp (p := pair s) (q := pair t) (r := p) k j.1)).trans ?_
    exact (e.program.arrow_comp (p := q) (q := pair s) (r := p) i.2 (Go.seq t k j.1)).trans
      (congrArg _ (conjugate c q.val.box))
  change IsIso (F.map (e.program.arrow q p (c.glimmer _)))
  rw [← eq, F.map_comp, F.map_comp]
  have : IsIso (F.map u) := shot q s t
  infer_instance

end LitArc
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

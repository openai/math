module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Lean
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-! # Basic edicts lean -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

theorem same_eq {A B : Batch M.N} {f g : MX M A B} (eq : f = g) {U} : MX.Same U f g := by
  cases eq; exact .refl _

open Program
namespace Basic

variable {e} (h : e.Basic)
include h

theorem leanLeft (p : e.Packet) (d : D) :
    e.loom.Pass (base M d * p.val) (e.lean p d).val (Rib.left p.val.box) :=
  Loom.pass h.good (add_comm _ _) (Rib.guarded_left h.good _)

theorem leanRight (p : e.Packet) (d : D) :
    e.loom.Pass (p.val * base M d) (e.lean p d).val (Rib.right p.val.box) :=
  Loom.pass h.good rfl (Rib.guarded_right h.good _)

theorem lean_go {p q : e.Packet} {b f} (d : D) (a : e.program.Go b p.val q.val f) :
    e.program.Go b (e.lean p d).val (e.lean q d).val f := by
  have u := Go.wl p.ok q.ok (e.pure d).ok a
  have v := Go.seq (e.pure_compatible d q) u (h.leanLeft q d).1
  have k := Go.seq (e.pure_compatible d p) (h.leanLeft p d).2 v
  have eq : (Rib.left p.val.box).inv.seq
      ((f.wl _).seq (Rib.left q.val.box).hom) = f := by
    rw [← Rib.left_nat, Rib.inv_hom_seq]
  cases b <;> exact k.congr (same_eq eq)

theorem relief_base {d} (hd : e.head.eff d) :
    e.program.Go false 1 (base M (-d)) (MX.id _ _) :=
  .invited ⟨.extra (.relief hd), Loom.legal h.good (.id (p := (1 : Sheet M.N D)))⟩

theorem leans : e.Leans where
  go := h.lean_go
  slide {p d} hd := by
    have u := Go.wl e.unit.ok (e.pure (-d)).ok p.ok (h.relief_base hd)
    have v := Go.seq (e.compatible_symm (e.pure_compatible _ _)) u (h.leanRight p (-d)).1
    have k := Go.seq (e.compatible_symm (e.pure_compatible _ _))
      (Loom.right h.good p.val).2 v
    have eq : (Rib.right p.val.box).inv.seq
        (((MX.id _ _).wl p.val.box).seq (Rib.right p.val.box).hom) = MX.id _ _ := by
      rw [MX.wl_id, MX.id_seq, Rib.inv_hom]
    exact k.congr (same_eq eq)

end Basic

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

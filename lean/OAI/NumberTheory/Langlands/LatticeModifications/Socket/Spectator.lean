module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Spectator wires

Socket cut operations `rcyl`, `lcyl` for adding spectator wires on the right,
respectively left. These are just the PP operations from its porthole.
Here we record some algebra in socket language.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Socket

open scoped Ac

variable {B : Bench} (s : Socket B)
variable {X Y : B.N} (Z : B.N)

abbrev rcyl (p : Sb (s.eye.eval X)) :=
  s.port.cyl Z p

abbrev lcyl (p : Sb (s.eye.eval X)) : Sb (s.eye.eval (Z ⊗ₒ X)) :=
  s.port.ten.lcyl Z p

lemma lcyl_eq (p : Sb (s.eye.eval X)) :
    s.lcyl Z p = (s.eye.eval.map (tBraid X Z).hom).push (s.rcyl Z p) := rfl

lemma rcyl_top : s.rcyl Z (⊤ : Sb (s.eye.eval X)) = ⊤ := s.port.ten.cyl_top _

lemma rcyl_bot : s.rcyl Z (⊥ : Sb (s.eye.eval X)) = ⊥ := s.port.ten.cyl_bot _

lemma rcyl_sup (p q : Sb (s.eye.eval X)) :
    s.rcyl Z (p ⊔ q) = s.rcyl Z p ⊔ s.rcyl Z q :=
  s.port.ten.cyl_sup Z p q

lemma rcyl_inf (p q : Sb (s.eye.eval X)) :
    s.rcyl Z (p ⊓ q) = s.rcyl Z p ⊓ s.rcyl Z q :=
  s.port.ten.cyl_inf Z p q

lemma rk_rcyl (p : Sb (s.eye.eval X)) :
    rk (s.rcyl Z p) = rk p * B.rank Z := by
  rw [← s.fit.rank]
  exact s.port.sz p Z

lemma gap_rcyl (p q : Sb (s.eye.eval X)) :
    gap (s.rcyl Z p) (s.rcyl Z q) = gap p q * B.rank Z := by
  rw [gap, ← rcyl_inf, rk_rcyl, rk_rcyl, ← sub_mul]
  rfl

section
variable (f : Mor (s.eye.eval X) (s.eye.eval Y))

lemma rcyl_push (p) :
    s.rcyl Z (f.push p) = (s.eye.active.wr f Z).push (s.rcyl Z p) := by
  rw [← s.fit.wr]
  exact s.port.ten.cyl_push ..

lemma rcyl_pull (q) :
    s.rcyl Z (f.pull q) = (s.eye.active.wr f Z).pull (s.rcyl Z q) := by
  rw [← s.fit.wr]
  exact s.port.ten.cyl_pull ..

lemma rcyl_range :
    s.rcyl Z f.range = (s.eye.active.wr f Z).range := by
  rw [← Mor.push_top, rcyl_push, rcyl_top, Mor.push_top]

lemma rcyl_ker :
    s.rcyl Z f.ker = (s.eye.active.wr f Z).ker := by
  rw [← Mor.pull_bot, rcyl_pull, rcyl_bot, Mor.pull_bot]

end

lemma lcyl_top : s.lcyl Z (⊤ : Sb (s.eye.eval X)) = ⊤ := s.port.ten.lcyl_top _

lemma lcyl_bot : s.lcyl Z (⊥ : Sb (s.eye.eval X)) = ⊥ := s.port.ten.lcyl_bot _

lemma lcyl_sup (p q : Sb (s.eye.eval X)) :
    s.lcyl Z (p ⊔ q) = s.lcyl Z p ⊔ s.lcyl Z q :=
  s.port.ten.lcyl_sup Z p q

lemma lcyl_inf (p q : Sb (s.eye.eval X)) :
    s.lcyl Z (p ⊓ q) = s.lcyl Z p ⊓ s.lcyl Z q :=
  s.port.ten.lcyl_inf Z p q

lemma rk_lcyl (p : Sb (s.eye.eval X)) :
    rk (s.lcyl Z p) = rk p * B.rank Z := by
  rw [lcyl_eq, ← rk_rcyl]
  exact (len _).sb_push_monic (s.eye.eval.iso (tBraid X Z)).hom_monic _

lemma gap_lcyl (p q : Sb (s.eye.eval X)) :
    gap (s.lcyl Z p) (s.lcyl Z q) = gap p q * B.rank Z := by
  rw [gap, ← lcyl_inf, rk_lcyl, rk_lcyl, ← sub_mul]
  rfl

section
variable (f : Mor (s.eye.eval X) (s.eye.eval Y))

lemma lcyl_push (p) :
    s.lcyl Z (f.push p) = (s.eye.active.wl Z f).push (s.lcyl Z p) := by
  rw [lcyl_eq, lcyl_eq, rcyl_push, ← Mor.seq_push, ← Mor.seq_push, s.eye.active.wr_braid]

lemma lcyl_pull (q) :
    s.lcyl Z (f.pull q) = (s.eye.active.wl Z f).pull (s.lcyl Z q) := by
  rw [lcyl_eq, lcyl_eq, rcyl_pull]
  apply (s.eye.eval.iso (tBraid X Z)).hom_epic.pull_injective
  erw [(s.eye.eval.iso (tBraid X Z)).hom_monic.pull_push, ← Mor.seq_pull]
  erw [← s.eye.active.wr_braid, Mor.seq_pull, (s.eye.eval.iso (tBraid Y Z)).hom_monic.pull_push]

lemma lcyl_range :
    s.lcyl Z f.range = (s.eye.active.wl Z f).range := by
  rw [← Mor.push_top, lcyl_push, lcyl_top, Mor.push_top]

lemma lcyl_ker :
    s.lcyl Z f.ker = (s.eye.active.wl Z f).ker := by
  rw [← Mor.pull_bot, lcyl_pull, lcyl_bot, Mor.pull_bot]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Socket

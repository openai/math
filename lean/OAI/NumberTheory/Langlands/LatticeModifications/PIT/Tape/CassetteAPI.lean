module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-! # Tape API (fire and MX) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p q r : Batch M.N} {U : UFrame I} {a : Region M}

namespace Tape

@[simp] theorem fire_seq (f : Tape M p q) (g : Tape M q r) (i) :
    (f.seq g).fire i = f.fire i ≫ₐ g.fire i := M.fire_seq ..

@[simp] theorem fire_id (p i) : (Tape.id M p).fire i = aid _ := M.fire_id ..

theorem Same.fire {f g : Tape M p q} (h : f.Same U g) :
    ∀ᶠ i in U.f, f.fire i = g.fire i := by
  filter_upwards [h] with i e
  rw [Tape.fire, Tape.fire, e]

theorem Uses.fire {f : Tape M p q} (h : f.Uses U a) :
    ∀ᶠ i in U.f, (M.bench i).s.Supports (a i) (f.fire i) := by
  filter_upwards [h] with i hi
  apply M.supports_fire
  exact hi

@[simp] theorem mx_tape (f : Tape M p q) (k) : f.mx.tape k = f := rfl

theorem Uses.mx {f : Tape M p q} (h : f.Uses U a) : f.mx.Uses U a := by
  filter_upwards [h] with i hi
  exact fun _ => hi

theorem Same.mx {f g : Tape M p q} (h : f.Same U g) : f.mx.Same U g.mx := by
  filter_upwards [h] with i hi
  exact fun _ => hi

theorem mx_seq (f : Tape M p q) (g : Tape M q r) :
    (f.seq g).mx = f.mx.seq g.mx := rfl

theorem mx_wl (f : Tape M p q) (r) : (f.wl r).mx = f.mx.wl r := rfl

theorem mx_wr (f : Tape M p q) (r) : (f.wr r).mx = f.mx.wr r := rfl

theorem uses_cut {f : MX M p q} (h : f.Uses U a) (k) : (f.tape k).Uses U a := by
  filter_upwards [h] with i hi
  exact hi (k i)

theorem same_cut {f g : MX M p q} (h : f.Same U g) (k) :
    (f.tape k).Same U (g.tape k) := by
  filter_upwards [h] with i hi
  exact hi (k i)

end Tape

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

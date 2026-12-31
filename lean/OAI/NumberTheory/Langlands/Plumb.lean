module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Rebase
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Duo
import OAI.NumberTheory.Langlands.Harness

/-! # Comparing split columns -/

public section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {d : ℝ} {x y x' y' : Fr p ι}

lemma mate_iff (hx : Mate d x x') (hy : Mate d y y') :
    Mate d x y ↔ Mate d x' y' :=
  ⟨fun h => hx.symm.trans (h.trans hy), fun h => hx.trans (h.trans hy.symm)⟩

lemma mate_left (g : Fr p ι) :
    Mate d (g*x) (g*y) ↔ Mate d x y :=
  ⟨fun h => by simpa using h.left g⁻¹, fun h => h.left g⟩

lemma mate_contr {n : ℕ} {x y : Fr p (Fin n)} :
    Mate d (MGL.contragredient x) (MGL.contragredient y) ↔ Mate d x y := by
  have f {x y : Fr p (Fin n)} (h : Mate d x y) :
      Mate d (MGL.contragredient x) (MGL.contragredient y) :=
    ⟨contragredient_subAt h.2, contragredient_subAt h.1⟩
  exact ⟨fun h => by simpa using f h,f⟩

end OAI.NumberTheory.Langlands.Fr

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Fr Coil Matrix

variable {p : Nat.Primes}

lemma mate_twist {ι : Type} [Fintype ι] [DecidableEq ι] {x y : Fr p ι} (k) (d : ℝ) :
    Mate d (twist p k x) (twist p k y) ↔ Mate (d / (p : ℝ)^k) x y := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  nth_rw 1 [← mul_div_cancel₀ d (zpow_pos hp k).ne']
  simp only [Mate, twist_subAt]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p}

lemma mate_combine [HaveBridge] {x x' y y' : S.Rows (FrameC p)} (r) :
    Mate r (l.combine (x,x')) (l.combine (y,y')) ↔
      (∀ e, Mate r (x e) (y e)) ∧ (∀ e, Mate r (x' e) (y' e)) := by
  have hb := l.integral_Bf r
  rw [combine_fill,combine_fill,mate_iff (hb.unit _) (hb.unit _),
    mate_left,Shelf.mate_fill]
  simp [Bool.forall_bool,loadRows_true,loadRows_false,mate_contr]

namespace Plate

variable {a : S.QuakeShape} {s s' : Bool} {X : l.Plate a s} {Y : l.Plate a s'}

local notation "c" s:arg d:arg u:arg => Cursor.main (QuakeShape.arr a s) p d u

lemma mate_mainAt [HaveBridge] (r d u) :
    Mate r (X.mainAt (c s d u)) (Y.mainAt (c s' d u)) ↔
      (∀ e, Mate (r / (p : ℝ) ^ (c s d u).1)
        (X.vertex (c s d u).2.1 e) (Y.vertex (c s' d u).2.1 e)) ∧
      (∀ e, Mate (r / (p : ℝ) ^ (c s d u).1)
        (X.vertex (c s d u).2.2 e) (Y.vertex (c s' d u).2.2 e)) := by
  rw [mainAt, mainAt, show (c s' d u).1 = (c s d u).1 from rfl,
    mate_twist, mate_combine]

lemma mate_auxAt (r i v) :
    Mate r (X.auxAt i v) (Y.auxAt i v) ↔
      (v.2 → Mate (r / (p : ℝ)^v.1) (X.aux i) (Y.aux i)) := by
  rw [auxAt, auxAt]
  split <;> simp_all [Mate.refl, mate_twist,mate_contr]

lemma mate_peel_main (hz : X.z = Y.z) (r d u) :
    Mate r (X.peel d none u) (Y.peel d none u) ↔
      Mate r (X.mainAt (c s d u)) (Y.mainAt (c s' d u)) := by
  rw [peel,peel,hz,mate_left]

lemma mate_peel_aux (hz : X.z = Y.z) (r d i u) :
    Mate r (X.peel d (some i) u) (Y.peel d (some i) u) ↔
      Mate r (X.auxAt i (Cursor.aux p d i u)) (Y.auxAt i (Cursor.aux p d i u)) := by
  rw [peel,peel,auxM,auxM,hz,mate_left]

end Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

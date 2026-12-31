module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Console
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bath
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.BathOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Thermal.Walk
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Thermal.Lag

/-! Supply bath symmetry and rare-motion properties for Air. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
variable {R : Type} [CommRing R] [Finite R] (g : DigitPack R)
variable {S : Static} (T : Thermal S)

namespace DigitPack

lemma agree_mul (c : g.S) (i) {x y : g.S} (h : g.strip.Agree i x y) :
    g.strip.Agree i (c*x) (c*y) := by
  simpa [dotProduct] using g.agree_dot (fun _ : Unit => x) (fun _ => y) (fun _ => c) fun _ => h

lemma agree_slide (c : g.S) (i) (x y z t : g.S) (h : g.strip.Agree i x y) :
    g.strip.Agree i (z + c*x) (t + c*y) ↔ g.strip.Agree i z t := by
  have a : g.strip.Agree i (z + c*x) (z + c*y) := by
    rw [add_comm z, add_comm z, agree_translate]
    exact agree_mul g _ _ h
  rw [← agree_translate g z t (c*y)]
  exact ⟨fun b j hj => (a j hj).symm.trans (b j hj),
    fun b j hj => (a j hj).trans (b j hj)⟩

def unit (c : (g.S)ˣ) : g.Solo.Gate g.Solo :=
  ⟨{ toFun := (c.val * ·)
     invFun := ((c⁻¹).val * ·)
     left_inv := by intro; simp
     right_inv := by intro; simp }, trivial⟩

end DigitPack
namespace Thermal

lemma bathSolo_unit (c : (g.S)ˣ) :
    S.run (g.unit c).port (T.bathSolo g) = T.bathSolo g := by
  apply T.gate_lag
  intro i x y
  change g.strip.Agree i ((c⁻¹).val * x) ((c⁻¹).val * y) ↔ g.strip.Agree i x y
  refine ⟨fun h => ?_, g.agree_mul _ _⟩
  simpa using g.agree_mul c.val _ h

lemma bathSolo_shove (c : g.S) :
    S.run (shove (B := g.Solo) (fun x : g.Solo => c * x)).port
        (S.screen.adjoin (T.bathSolo g) (T.bathSolo g)) =
      S.screen.adjoin (T.bathSolo g) (T.bathSolo g) := by
  have h := (T.walk_lag g.strip).adjoin (T.walk_lag g.strip)
  refine (h.run _).eq_of h ?_
  intro i x y
  exact and_congr_right fun a => g.agree_slide _ _ _ _ _ _ a

variable {A : Alphabet} {q : Rare} {e : ℝ}

lemma Walk.calm (ht : ∀ {B} (p : Port B A), Calm S.toRack q (T.tag p 1) e)
    {n : ℕ} {u : S.Flag A} {r : Fin n → A → A → Prop}
    (h : T.Walk u r) : Calm S.toRack q u (n*e) := by
  induction n generalizing u with
  | zero =>
    rw [Walk] at h
    rw [h, Nat.cast_zero, zero_mul]
    exact Calm.zero _
  | succ n ih =>
    rw [Walk] at h
    obtain ⟨X,Y,rfl,⟨B,p,rfl,_⟩,h⟩ := h
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * e)]
    exact (ht p).add (ih h)

lemma calm_bathSolo (ht : ∀ {B} (p : Port B g.Solo), Calm S.toRack q (T.tag p 1) e) :
    Calm S.toRack q (T.bathSolo g) (g.D*e) :=
  (T.walk_lag _).calm T ht

end Thermal
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

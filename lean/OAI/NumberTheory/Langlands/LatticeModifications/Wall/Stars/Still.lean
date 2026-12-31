module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounded
import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window.Setup
import OAI.NumberTheory.Langlands.LatticeModifications.Proximity

/-! # Still groups for constellations

The subgroup in each coin row literally fixes the whole piece for that
year Valid. Thus coset representatives work even for raw translations
of a supported cycle.
-/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars
open AG Space

variable {R : Roster} {S : Shape R} {a : ℕ} {l : Eon}

lemma still (h : l.Valid S a) (i : R.I) {v} (hv : v ∈ R.keystone l.t) :
    bounded.ι R.p R.k R.σ (S.profile i).word a ≫ marked.translate (v i) _ = bounded.ι .. := by
  let w := (S.profile i).word
  let F : Scansion.Window R.p R.k R.n R.E := ⟨R.σ,w,none⟩
  have := Nat.cast_le.mp (h.safe i).path
  refine F.still_of_sameJet _ _ ((latSpace.sameJet_point_iff _ _ _).mpr ?_)
  exact J.congruence_anti
    (show w.length + w.length + a + a ≤ l.t by unfold w; omega) (hv i trivial)

lemma coset (h : l.Valid S a) (i : R.I) {j k} (e : j⁻¹ * k ∈ R.keystone l.t) :
    bounded.ι R.p R.k R.σ (S.profile i).word a ≫ marked.translate (k i) _ =
      bounded.ι R.p R.k R.σ (S.profile i).word a ≫ marked.translate (j i) _ := by
  rw [← mul_inv_cancel_left j k]
  rw [Pi.mul_apply, marked.translate_mul, ← Category.assoc, still h i e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars

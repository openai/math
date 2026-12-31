module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.AG.Gr.Linear
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shield
import OAI.NumberTheory.Langlands.LatticeModifications.VPin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.AG.Gr.Extension

/-!
# Linearity of ordinary special actors
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R)

private lemma baseLinear : Gr.LinearGroup (S.castle 1) :=
  ⟨{
    ι := S.Entry
    rep := {
      act := shield
      one := shield_one
      mul := shield_mul
      map f g x := shield_map g x f
    }
    P := motto
    deg := Ink.arches S
    χ g := motto (crest g)
    χ_unit := motto_crest_unit
    map_P f x := motto_map x f
    smul_P c x := motto_smul x c
    semi := motto_shield
    base := crest (A := CommAlgCat.of R.k R.k) 1
    good := motto_crest_unit _
    gauge _ h := (crest_surjective h).choose
    map_gauge f x h h' := crest_injective (by
      rw [crest_map,(crest_surjective h).choose_spec,(crest_surjective h').choose_spec]; rfl)
    equiv g _ h h' := crest_injective (by
      rw [crest_mul,(crest_surjective h).choose_spec,(crest_surjective h').choose_spec])
  }⟩


private def kernel (n : ℕ) [NeZero n] :
    Gr.VectorKernel (S.castleLower (JetRing.pinPrec n)) S.Entry where
  isHom := S.isHom_castleLower _
  sectionMap := S.castleRefill (by exact_mod_cast Nat.pos_of_neZero n) _
  split x := (refill (by exact_mod_cast Nat.pos_of_neZero n) (JetRing.pinPrec n) x).choose_spec.2
  vec := castlePin n
  map_vec f v := map_castlePin n v f
  vec_add := castlePin_add n
  inj _ := castlePin_injective n
  q_vec := lower_castlePin n
  surj _ := castlePin_range n

theorem castle_linear (n : ℕ) [NeZero n] : Gr.LinearGroup (S.castle n) := by
  have h := Nat.pos_of_neZero n
  induction n, h using Nat.le_induction with
  | base =>
    rw [show (↑(Nat.succ 0) : ℕ∞) = 1 by simp]
    exact S.baseLinear
  | succ n h ih =>
    have : NeZero n := ⟨by omega⟩
    rw [Nat.cast_succ]
    exact ih.of_kernel (by simpa using S.castle_affine (n+1)) (S.kernel n)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

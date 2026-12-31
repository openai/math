module

public import OAI.NumberTheory.Langlands.GateBound
import OAI.NumberTheory.Langlands.RotorRank

/-!
# Thickening a gate

If the rectangles tested after all paddings are sufficiently expanding,
a single universal insertion built from the rotor has small kernel.
We reduce to the Hall result by tensoring on the right with a dummy input
of rank reciprocal to the desired size.
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

variable {N : Ac.{u}} {C : Ac.{v}} [Tensor N]

namespace SemiAct

variable {S : SemiAct C N}
variable {X Z : C} {Y A B : N}

variable (h : S.Coherent)
include h

/-- Insert after extending by `B` is insert up to an associator. -/
private theorem insert_pad {E : N}
    (g : Mor A ((Y ⊗ₒ B) ⊗ₒ E)) (f : Mor (S X Y) Z) :
    S.insert g (S.insert (aid (Y ⊗ₒ B)) f) ≫ₐ (S.assoc ..).hom =
      S.insert (g ≫ₐ (tAssoc ..).hom) f := by
  rw [insert_pre, insert, Mor.seq_assoc, Mor.seq_assoc, S.insert_extend _ _ h,
    IsoA.inv_hom_seq, tMap_aid, Mor.aid_seq]

private theorem carry_pad (B E : N) (f : Mor (S X Y) Z) :
    S.insert (aid (Y ⊗ₒ B)) (S.carried f E) ≫ₐ (S.assoc ..).hom =
      S.carried (S.insert (aid (Y ⊗ₒ B)) f) E ≫ₐ (S.assoc ..).hom ≫ₐ
      S.map (aid Z) (tBraid ..).hom := by
  rw [S.insert_carried _ _ h]
  simp only [carried, insert, Mor.seq_assoc]

omit h
variable [Abel C] {r : N → ℝ} {ℓ : Length C ℝ}
variable (σ : S.RotorSpec r ℓ)
include σ

private theorem rk_pad (B : N) (f : Mor (S X Y) Z) :
    ℓ.rk (S.insert (aid (Y ⊗ₒ B)) f) = ℓ.rk f * r B := by
  rw [insert, S.map_aid, Mor.aid_seq, ℓ.rk_epic_seq (S.assoc ..).inv_epic, σ.rk_right]

private theorem rk_carry_pad (B E : N) (f : Mor (S X Y) Z)
    (U : Sb (S X E)) :
    ℓ.sb ((S.carried (S.insert (aid (Y ⊗ₒ B)) f) E).push
      ((S.right _).sub U)) =
    ℓ.sb ((S.carried f E).push ((S.right _).sub U)) * r B := by
  unfold AF.sub
  rw [← Mor.range_seq, ← Mor.range_seq]
  change ℓ.rk (S.map U.incl (aid _) ≫ₐ _) = ℓ.rk (S.map U.incl (aid _) ≫ₐ _) * _
  have hz : (S.map (aid Z) (tBraid B E).hom).IsIso :=
    (S.left Z).map_isIso (tBraid ..).hom_isIso
  rw [← ℓ.rk_seq_monic _ ((S.assoc ..).hom_monic.seq hz.monic), Mor.seq_assoc,
    ← carry_pad σ.coherent, ← Mor.seq_assoc, ℓ.rk_seq_monic _ (S.assoc ..).hom_monic]
  have i := S.insert_comp (aid (Y ⊗ₒ B)) (S.carried f E) U.incl (aid _)
  simp only [S.map_aid, Mor.seq_aid] at i
  rw [← i, rk_pad σ]

private theorem rk_thickValve (A B : N) (w : Spigot (Y ⊗ₒ B)) (f : Mor (S X Y) Z) :
    ℓ.rk (S.insert (thickValve A B w).feed f) =
      ℓ.rk (S.insert w.val (S.insert (aid (Y ⊗ₒ B)) f)) * r A := by
  simp only [thickValve]
  rw [← σ.rk_right, ← Mor.seq_assoc, ← insert_pad σ.coherent,
    ℓ.rk_seq_monic _ (S.assoc ..).hom_monic,
    ← ℓ.rk_epic_seq (S.assoc ..).hom_epic, ← S.insert_extend _ _ σ.coherent,
    ℓ.rk_seq_monic _ (S.assoc ..).hom_monic]

variable {size err : ℝ} (hs : 0 < size)

include hs
private theorem gate_pad (hb : r B = size⁻¹) {f : Mor (S X Y) Z}
    (hg : GateBound S r ℓ f size err) :
    GateBound S r ℓ (S.insert (aid (Y ⊗ₒ B)) f) 1 (err / size) := by
  intro E hE U
  rw [one_mul, rk_carry_pad σ, hb, div_mul_eq_mul_div, ← div_eq_mul_inv,
    ← add_div, le_div_iff₀' hs]
  exact hg E hE U

omit hs
variable [SemiRotorKit.{u, v}]

private theorem gate_insert {f : Mor (S X Y) Z} (hg : GateBound S r ℓ f 1 err)
    {w : Spigot Y} (hw : w.Rotor r) : ℓ X - ℓ.rk (S.insert w.val f) ≤ err := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨E, U, V, hE, hh, hc⟩ := (SemiRotorKit.rotor σ hw).hall f hε
  rw [σ.len] at hc
  apply le_of_mul_le_mul_right _ hE
  linarith [hg E hE U, ℓ.sb_mono hh]

include hs
private theorem thick_drip (ha : r A = size) (hb : r B = size⁻¹)
    {w : Spigot (Y ⊗ₒ B)} (hw : w.Rotor r) :
    (thickValve A B w).Drip S r ℓ size := by
  intro X Z f err hg
  have hr := (le_div_iff₀ hs).mp (gate_insert σ (gate_pad σ hs hb hg) hw)
  rw [eq_sub_of_add_eq (ℓ.ker_add_rk _), σ.len,
    rk_thickValve σ, show (thickValve A B w).source = w.carrier ⊗ₒ A from rfl,
    σ.rank.tensor, hw.rank, one_mul, ha, ← sub_mul]
  exact hr

end SemiAct

public theorem thickValveAPI [SemiRotorKit.{u, v}] : ThickValveAPI.{u, v} where
  drip σ _ hs _ _ ha hb _ _ hw := SemiAct.thick_drip σ hs ha hb hw

end OAI.NumberTheory.Langlands

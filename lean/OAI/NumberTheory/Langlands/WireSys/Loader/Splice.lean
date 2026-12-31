module

public import OAI.NumberTheory.Langlands.WireSys.Image
public import OAI.NumberTheory.Langlands.WireSys.Loader
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Composing batteries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Loader

open scoped Ac

variable {C : Ac} [Tensor C] {S T U : WireSys C} {X Y Z H K : C}

namespace Ext

variable (L M : S.Loader T H)

def agree : S.Sub where
  mem p := L.cut p = M.cut p
  bot := L.bot.trans M.bot.symm
  top := L.top.trans M.top.symm
  inf hp hq := by rw [L.inf, M.inf, hp, hq]
  sup hp hq := by rw [L.sup, M.sup, hp, hq]
  pre f _ hp := by rw [L.pre, M.pre, hp]
  map f _ hp := by rw [L.map, M.map, hp]
  cyl Y _ _ hp := by rw [L.cyl, M.cyl, hp]

theorem closed : (agree L M).AttainClosed := by
  intro X p hp
  show L.cut p = M.cut p
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  suffices ∀ ε : ℝ, 0 < ε → dist (L.cut p) (M.cut p) ≤ T.mass H * ε by
    rcases (T.mass_nonneg H).eq_or_lt with hz|hz
    · simpa [← hz] using this 1 one_pos
    refine le_of_forall_pos_le_add fun ε he => ?_
    simpa [mul_div_cancel₀ _ hz.ne'] using this (ε / T.mass H) (by positivity)
  intro ε he
  obtain ⟨Y, q, hy, hq, d⟩ := hp _ (half_pos he)
  change L.cut q = M.cut q at hq
  apply le_of_mul_le_mul_right _ hy
  rw [← L.mass Y, ← T.dist_cyl12, ← L.cyl, ← M.cyl]
  refine (dist_triangle _ (L.cut q) _).trans ?_
  rw [L.distance, hq, M.distance, dist_comm q, ← mul_add, mul_assoc, L.mass Y]
  exact mul_le_mul_of_nonneg_left (by linarith) (T.mass_nonneg H)

end Ext

theorem ext_of_generate (L M : S.Loader T H) {ι : Type*} (f : ι → U.Emb S)
    (g : (⨆ i, (f i).range).attain = ⊤)
    (h : ∀ i {X} (p : U.pred X), L.cut (f i p) = M.cut (f i p))
    (p : S.pred X) : L.cut p = M.cut p := by
  have a : (⨆ i, (f i).range).attain ≤ Ext.agree L M :=
    Sub.attain_le (iSup_le (by rintro i Z _ ⟨q,rfl⟩; exact h i q)) (Ext.closed L M)
  rw [g] at a
  exact a (p := p) trivial

variable {J : C} (M : T.Loader U K) (L : S.Loader T H)
  (e : IsoA J (K ⊗ₒ H))

/-- Splicing batteries K,H at J. -/
abbrev fork (X) : IsoA (J ⊗ₒ X) (K ⊗ₒ H ⊗ₒ X) :=
  ((tRight X).iso e).trans (tAssoc ..)

lemma fork_nat (f : Mor X Y) :
    J ◁ₐ f ≫ₐ (fork e Y).hom = (fork e X).hom ≫ₐ K ◁ₐ (H ◁ₐ f) := by
  change _ ≫ₐ e.hom ▷ₐ Y ≫ₐ _ = (e.hom ▷ₐ X ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc, ← tAssoc_nat, tMap_aid, ← Mor.seq_assoc, wl_seq_wr,
    ← Mor.seq_assoc, wr_seq_wl]

lemma fork_assoc (X Y : C) :
    (tAssoc J X Y).hom ≫ₐ (fork e (X ⊗ₒ Y)).hom =
      (fork e X).hom ▷ₐ Y ≫ₐ (tAssoc K (H ⊗ₒ X) Y).hom ≫ₐ K ◁ₐ (tAssoc H X Y).hom := by
  change _ ≫ₐ e.hom ▷ₐ (X ⊗ₒ Y) ≫ₐ _ = (e.hom ▷ₐ X ≫ₐ _) ▷ₐ Y ≫ₐ _
  rw [wr_seq, Mor.seq_assoc, tPentagon, ← Mor.seq_assoc (_ ▷ₐ Y), tAssoc_nat,
    tMap_aid, Mor.seq_assoc]

def splice : S.Loader U J where
  cut {X} p := U.pre (fork e X).hom (M.cut (L.cut p))
  mass X := (M.mass X).trans (L.mass X)
  rank {X} p := by
    rw [← U.map_inv]
    refine (U.rk_map_hom (fork e X).symm _).trans ?_
    rw [M.rank, L.rank, U.mass_iso e,
      mass_tensor, M.mass H, mul_assoc]
  inf p q := by rw [L.inf, M.inf, U.pre_inf]
  pre f p := by rw [L.pre, M.pre, ← U.pre_seq, ← fork_nat, U.pre_seq]
  cyl {X} Y p := by
    apply (U.iso (fork e (X ⊗ₒ Y))).injective
    rw [PP.iso_apply, PP.iso_apply, ← U.map_inv, U.map_hom_inv, L.cyl, TensorPP.cyl12,
      M.map, M.cyl]
    unfold TensorPP.cyl12
    rw [← U.map_seq (tAssoc J ..).hom, fork_assoc, U.map_seq,
      ← U.ten.cyl_map, ← U.map_inv, U.map_hom_inv, U.map_seq]

lemma splice_cut (p : S.pred X) :
    U.map (fork e X).hom ((M.splice L e).cut p) = M.cut (L.cut p) := by
  change U.map _ (U.pre _ _) = _
  rw [← U.map_inv, U.map_hom_inv]

end OAI.NumberTheory.Langlands.WireSys.Loader

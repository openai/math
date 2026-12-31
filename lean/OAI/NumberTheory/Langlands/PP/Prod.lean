module

public import OAI.NumberTheory.Langlands.PP.CutsBasic
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.CutsModel

/-!
# Binary direct sums of predicates
-/

public section

namespace OAI.NumberTheory.Langlands.PP

open scoped Ac
open bip

variable {C : Ac} (S : PP C) {X Y Z W : C}

theorem prod_eq_inf (p : S.pred X) (q : S.pred Y) :
    S.prod p q = S.pre fst p ⊓ S.pre snd q := rfl

theorem prod_eq_sup (p : S.pred X) (q : S.pred Y) :
    S.prod p q = S.map inl p ⊔ S.map inr q := by simp [prod_eq_inf, pp_chase]

theorem le_prod_iff {r : S.pred (bip X Y)} {p q} :
    r ≤ S.prod p q ↔ S.map fst r ≤ p ∧ S.map snd r ≤ q := by
  rw [prod_eq_inf, le_inf_iff, map_le_iff, map_le_iff]

theorem prod_le_iff {r : S.pred (bip X Y)} {p q} :
    S.prod p q ≤ r ↔ p ≤ S.pre inl r ∧ q ≤ S.pre inr r := by
  rw [prod_eq_sup, sup_le_iff, map_le_iff, map_le_iff]

theorem prod_inf_prod (p p' : S.pred X) (q q' : S.pred Y) :
    S.prod p q ⊓ S.prod p' q' = S.prod (p ⊓ p') (q ⊓ q') := by
  rw [prod_eq_inf, prod_eq_inf, prod_eq_inf, pre_inf, pre_inf]
  exact inf_inf_inf_comm ..

theorem prod_sup_prod (p p' : S.pred X) (q q' : S.pred Y) :
    S.prod p q ⊔ S.prod p' q' = S.prod (p ⊔ p') (q ⊔ q') := by
  rw [prod_eq_sup, prod_eq_sup, prod_eq_sup, map_sup, map_sup]
  exact sup_sup_sup_comm ..

theorem prod_bot (p : S.pred X) :
    S.prod p (⊥ : S.pred Y) = S.map inl p := by simp [prod_eq_sup]

theorem bot_prod (q : S.pred Y) :
    S.prod (⊥ : S.pred X) q = S.map inr q := by simp [prod_eq_sup]

theorem prod_top (p : S.pred X) :
    S.prod p (⊤ : S.pred Y) = S.pre fst p := by simp [prod_eq_inf]

theorem top_prod (q : S.pred Y) :
    S.prod (⊤ : S.pred X) q = S.pre snd q := by simp [prod_eq_inf]

theorem prod_bot_bot : S.prod (⊥ : S.pred X) (⊥ : S.pred Y) = ⊥ := by simp [prod_bot]

theorem prod_top_top : S.prod (⊤ : S.pred X) (⊤ : S.pred Y) = ⊤ := by simp [prod_top]

theorem pre_prod (f : Mor Z (bip X Y)) (p q) :
    S.pre f (S.prod p q) = S.pre (f ≫ₐ fst) p ⊓ S.pre (f ≫ₐ snd) q := by
  rw [prod_eq_inf, pre_inf, pre_seq, pre_seq]

theorem map_prod (f : Mor (bip X Y) Z) (p q) :
    S.map f (S.prod p q) = S.map (inl ≫ₐ f) p ⊔ S.map (inr ≫ₐ f) q := by
  rw [prod_eq_sup, map_sup, map_seq, map_seq]

theorem pre_lift_prod (f : Mor Z X) (g : Mor Z Y) (p q) :
    S.pre (lift f g) (S.prod p q) = S.pre f p ⊓ S.pre g q := by
  simp [pre_prod]

theorem map_desc_prod (f : Mor X Z) (g : Mor Y Z) (p q) :
    S.map (desc f g) (S.prod p q) = S.map f p ⊔ S.map g q := by
  simp [map_prod]

theorem pre_inl_prod (p : S.pred X) (q : S.pred Y) :
    S.pre inl (S.prod p q) = p := by simp [pre_prod]

theorem pre_inr_prod (p : S.pred X) (q : S.pred Y) :
    S.pre inr (S.prod p q) = q := by simp [pre_prod]

theorem map_fst_prod (p : S.pred X) (q : S.pred Y) :
    S.map fst (S.prod p q) = p := by simp [map_prod]

theorem map_snd_prod (p : S.pred X) (q : S.pred Y) :
    S.map snd (S.prod p q) = q := by simp [map_prod]

theorem prod_le_prod_iff {p p' : S.pred X} {q q' : S.pred Y} :
    S.prod p q ≤ S.prod p' q' ↔ p ≤ p' ∧ q ≤ q' := by
  rw [le_prod_iff, map_fst_prod, map_snd_prod]

theorem prod_mono {p p' : S.pred X} {q q' : S.pred Y} (hp : p ≤ p') (hq : q ≤ q') :
    S.prod p q ≤ S.prod p' q' := S.prod_le_prod_iff.mpr ⟨hp,hq⟩

theorem prod_eq_prod_iff {p p' : S.pred X} {q q' : S.pred Y} :
    S.prod p q = S.prod p' q' ↔ p = p' ∧ q = q' := by
  rw [le_antisymm_iff, prod_le_prod_iff, prod_le_prod_iff, and_and_and_comm,
    ← le_antisymm_iff, ← le_antisymm_iff]

theorem map_bip_map_prod (f : Mor X Z) (g : Mor Y W) (p q) :
    S.map (bip.map f g) (S.prod p q) = S.prod (S.map f p) (S.map g q) := by
  rw [map_prod, inl_map, inr_map, map_seq, map_seq, prod_eq_sup]

theorem pre_bip_map_prod (f : Mor X Z) (g : Mor Y W) (p q) :
    S.pre (bip.map f g) (S.prod p q) = S.prod (S.pre f p) (S.pre g q) := by
  rw [pre_prod, map_fst, map_snd, pre_seq, pre_seq, prod_eq_inf]

theorem map_bip_iso_prod (f : IsoA X Z) (g : IsoA Y W) (p q) :
    S.map (bip.iso f g).hom (S.prod p q) = S.prod (S.map f.hom p) (S.map g.hom q) :=
  S.map_bip_map_prod ..

theorem prod_swap (p : S.pred X) (q : S.pred Y) :
    S.map (swap X Y).hom (S.prod p q) = S.prod q p := by
  rw [map_hom]
  show S.pre (lift snd fst) _ = _
  rw [pre_lift_prod, prod_eq_inf, inf_comm]

theorem prod_assoc (p : S.pred X) (q : S.pred Y) (r : S.pred Z) :
    S.map (assoc X Y Z).hom (S.prod (S.prod p q) r) = S.prod p (S.prod q r) := by
  rw [map_hom]
  show S.pre (lift (lift fst (snd ≫ₐ fst)) (snd ≫ₐ snd)) _ = _
  rw [pre_lift_prod, pre_lift_prod, pre_seq, pre_seq, inf_assoc, ← pre_inf]
  rfl

theorem prod_assoc_inv (p : S.pred X) (q : S.pred Y) (r : S.pred Z) :
    S.map (assoc X Y Z).inv (S.prod p (S.prod q r)) = S.prod (S.prod p q) r := by
  rw [← prod_assoc, map_inv_hom]

end OAI.NumberTheory.Langlands.PP

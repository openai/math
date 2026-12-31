module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# Balanced inputs: products and split injections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {T : TensorPP P.toRawPP} {L : P.Length} {X Y : C}
  {p : P.pred X} {q : P.pred Y} {x y ε δ : ℝ}

theorem Balanced.prod (hp : Balanced r T L p x ε) (hq : Balanced r T L q y δ)
    (h : Eval r T L) : Balanced r T L (P.prod p q) (x+y) (ε+δ) := by
  intro B u
  let e := (tLeft B).bipIso X Y
  have le : P.map e.hom (T.rect u (P.prod p q)) ≤ P.prod (T.rect u p) (T.rect u q) := by
    rw [P.le_prod_iff, ← P.map_seq, ← P.map_seq]
    unfold e
    rw [AF.bipIso_hom_fst, AF.bipIso_hom_snd]
    constructor
    · simpa only [P.map_fst_prod] using! T.map_wl_rect_le bip.fst u (P.prod p q)
    · simpa only [P.map_snd_prod] using! T.map_wl_rect_le bip.snd u (P.prod p q)
  rw [← h.map_hom e]
  apply (h.mono le).trans
  rw [L.prod]
  rw [mul_add, add_mul, add_add_add_comm]
  exact add_le_add (hp B u) (hq B u)

theorem Eval.split_len (h : Eval r T L) {i : Mor X Y} {j : Mor Y X} (e : i ≫ₐ j = aid _)
    (p : P.pred X) : L (P.map i p) = L p := by
  refine le_antisymm (h.map_le ..) ?_
  simpa only [← P.map_seq, e, P.map_aid] using h.map_le j (P.map i p)

theorem Balanced.split (hp : Balanced r T L p x ε) (h : Eval r T L)
    {i : Mor X Y} {j : Mor Y X} (e : i ≫ₐ j = aid _) :
    Balanced r T L (P.map i p) x ε := by
  intro B u
  let z := T.rect u (P.map i p)
  have le : z ≤ P.map (B ◁ₐ i) ⊤ :=
    (T.rect_le_lcyl ..).trans (by rw [T.lcyl_map]; exact P.map_mono _ le_top)
  have eq := P.map_pre_of_le le
  have sub : P.map (B ◁ₐ j) z ≤ T.rect u p := by
    simpa only [← P.map_seq, e, P.map_aid] using T.map_wl_rect_le j u (P.map i p)
  rw [← eq, ← P.map_seq, ← wl_seq, e, tMap_aid, P.map_aid] at sub
  rw [show T.rect u (P.map i p) = z from rfl, ← eq]
  exact (h.map_le ..).trans ((h.mono sub).trans (hp B u))

end OAI.NumberTheory.Langlands.Transverse

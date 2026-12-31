module

public import OAI.NumberTheory.Langlands.FreeBasic
public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# Rank determines length on presented predicates

Consequently a ranked free system is determined by its rank function on
arrows. More generally a compatible rank scaling yields a homomorphism
from the free system to any ranked system, scaling all lengths accordingly.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {S T : PP C} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable (L : S.Length G) {X Y Z : C}

theorem rank_aid (X : C) : L.rank (aid X) = L (⊤ : S.pred X) := by
  rw [rank, S.map_aid]

theorem rank_zero (X Y : C) : L.rank (0 : Mor X Y) = 0 := by
  rw [rank, S.map_zero, L.bot]

private theorem map_desc (S : PP C) (f : Mor X Y) (g : Mor Z Y) :
    S.map (bip.desc f g) ⊤ = S.map f ⊤ ⊔ S.map g ⊤ := by
  simp [pp_chase]

theorem ppair (f : Mor X Y) (g : Mor Z Y) :
    L (S.ppair f g) = L.rank (aid X) - L.rank (bip.desc f g) + L.rank g := by
  rw [rank_aid, rank, map_desc, rank, sub_add_eq_add_sub, eq_sub_iff_add_eq]
  have hx := L.add f ⊤
  rw [top_inf_eq] at hx
  rw [RawPP.ppair, L.add f (S.pre f _), S.map_pre,
    inf_eq_right.mpr (S.pre_mono f bot_le), hx, add_assoc, add_assoc]
  congr 1
  rw [add_comm, L.sup_add_inf]

theorem eval (p : Cospan X) :
    L (p.eval S) = L.rank (aid X) - L.rank p.matrix + L.rank p.g :=
  L.ppair ..

section Transfer

variable (M : T.Length H) (s : G →+ H)
    (hr : ∀ {X Y} (f : Mor X Y), M.rank f = s (L.rank f))

include hr

theorem eval_of_rank (p : Cospan X) : M (p.eval T) = s (L (p.eval S)) := by
  rw [eval, eval, hr, hr, hr, map_add, map_sub]

theorem transfers_of_rank [PartialOrder H] (hm : M.Strict) : S.Transfers T := by
  intro X p q hpq
  have e := L.eval_of_rank M s hr (p.inf q)
  rw [Cospan.eval_inf, Cospan.eval_inf, inf_eq_left.mpr hpq, ← L.eval_of_rank M s hr] at e
  exact inf_eq_left.mp (inf_le_left.eq_or_lt.resolve_right fun h => (hm h).ne e)

theorem app_of_rank (h : S.Hom T) {p : S.pred X} (hp : S.Presented p) :
    M (h p) = s (L p) := by
  obtain ⟨a,rfl⟩ := presented_iff.mp hp
  rw [h.app_eval]
  exact L.eval_of_rank M s hr _

theorem exists_hom_of_rank [PartialOrder H] (hm : M.Strict) (hs : S.Free) :
    ∃ h : S.Hom T, ∀ {X} (p : S.pred X), M (h p) = s (L p) :=
  ⟨hs.hom (L.transfers_of_rank M s hr hm),
    fun p => L.app_of_rank M s hr _ (hs p)⟩

end Transfer

theorem exists_hom_of_rank_eq [PartialOrder G] (M : T.Length G) (hm : M.Strict)
    (hs : S.Free) (hr : ∀ {X Y} (f : Mor X Y), M.rank f = L.rank f) :
    ∃ h : S.Hom T, ∀ {X} (p : S.pred X), M (h p) = L p :=
  L.exists_hom_of_rank M (.id G) hr hm hs

theorem exists_hom_of_rank_mul {R : Type} [Ring R] [PartialOrder R]
    (L : S.Length R) (M : T.Length R) (hm : M.Strict) (hs : S.Free) (r : R)
    (hr : ∀ {X Y} (f : Mor X Y), M.rank f = r * L.rank f) :
    ∃ h : S.Hom T, ∀ {X} (p : S.pred X), M (h p) = r * L p :=
  L.exists_hom_of_rank M (.mulLeft r) hr hm hs

end OAI.NumberTheory.Langlands.RawPP.Length

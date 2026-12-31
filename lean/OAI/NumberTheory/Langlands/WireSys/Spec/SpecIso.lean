module

public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Isometric specialization

An isometric specialization preserves all PP operations.
This follows first for inf and sup by comparing both ends
in the formula for the distance. To get direct and inverse
image, factor the arrow as a split mono followed by a split epi.
Then one operation (e.g. inverse image by a split epi)
is preserved automatically and also injective. Applying it
reduces preservation of the other operation to that of inf or sup.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.Spec
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y : C} (f : S.Spec T)
  (h : ∀ {X} (p q : S.pred X), dist (f.sp p) (f.sp q) = dist p q)

include h in
theorem iso_both (p q : S.pred X) :
    f.sp (p ⊓ q) = f.sp p ⊓ f.sp q ∧ f.sp (p ⊔ q) = f.sp p ⊔ f.sp q := by
  have e := h p q
  simp only [dist_eq_rdist, rdist_eq] at e
  rw [← f.rk_sp (p ⊔ q), ← f.rk_sp (p ⊓ q)] at e
  have i := f.sp_inf_le p q
  have s := f.le_sp_sup p q
  refine ⟨eq_of_le_of_rk_ge i ?_, (eq_of_le_of_rk_ge s ?_).symm⟩
  · linarith only [e, rk_strictMono.monotone s]
  · linarith only [e, rk_strictMono.monotone i]

include h in
private theorem iso_map_epi (u : Mor X Y) (v : Mor Y X) (hu : v ≫ₐ u = aid Y) (p) :
    f.sp (S.map u p) = T.map u (f.sp p) := by
  have : T.pre u (f.sp (S.map u p)) = T.pre u (T.map u (f.sp p)) := by
    rw [← f.sp_pre_of_split _ _ hu, S.pre_map, T.pre_map,
      (f.iso_both h _ _).2, f.sp_pre_of_split _ _ hu, f.sp_bot]
  simpa only [← T.pre_seq, hu, T.pre_aid] using congrArg (T.pre v) this

include h in
private theorem iso_pre_mono (u : Mor X Y) (v : Mor Y X) (hu : u ≫ₐ v = aid X) (q) :
    f.sp (S.pre u q) = T.pre u (f.sp q) := by
  have : T.map u (f.sp (S.pre u q)) = T.map u (T.pre u (f.sp q)) := by
    rw [← f.sp_map_of_split _ _ hu, S.map_pre, T.map_pre,
      (f.iso_both h _ _).1, f.sp_map_of_split _ _ hu, f.sp_top]
  simpa only [← T.map_seq, hu, T.map_aid] using congrArg (T.map v) this

include h in
theorem iso_map (u : Mor X Y) (p) : f.sp (S.map u p) = T.map u (f.sp p) := by
  rw [← bip.lift_snd (aid X) u, S.map_seq, T.map_seq,
    f.iso_map_epi h _ _ (bip.inr_snd _ _), f.sp_map_of_split _ _ (bip.lift_fst _ _)]

include h in
theorem iso_pre (u : Mor X Y) (q) : f.sp (S.pre u q) = T.pre u (f.sp q) := by
  rw [← bip.lift_snd (aid X) u, S.pre_seq, T.pre_seq,
    f.iso_pre_mono h _ _ (bip.lift_fst _ _), f.sp_pre_of_split _ _ (bip.inr_snd _ _)]

/-- Upgrade an isometric specialization to an embedding. -/
def isoEmb : S.Emb T where
  app := f.sp
  app_bot := f.sp_bot
  app_top := f.sp_top
  app_inf p q := (f.iso_both h p q).1
  app_sup p q := (f.iso_both h p q).2
  app_map := f.iso_map h
  app_pre := f.iso_pre h
  app_cyl := f.sp_cyl
  rk_app := f.rk_sp

@[simp] theorem isoEmb_app (p : S.pred X) : f.isoEmb h p = f.sp p := rfl
@[simp] theorem isoEmb_spec : (f.isoEmb h).spec = f := rfl

end OAI.NumberTheory.Langlands.WireSys.Spec

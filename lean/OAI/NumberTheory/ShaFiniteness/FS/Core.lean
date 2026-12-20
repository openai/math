module

public import OAI.NumberTheory.ShaFiniteness.FS.Tie

/-!
# Core realization on cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script}

variable [TapeTheory]
namespace Square

variable {S : Square D} {Good : S.tape.Cut → Prop}
  {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}

namespace Core

variable (H : S.Core Good view) {X Y : S.tape.Cut} {T : D.R}
include H

theorem inf (hx : Good X) (hy : Good Y) : Good (X ⊓ Y) := by
  simpa [S.tape.act_one] using (H.grade hx hy Op.good_one).1

theorem sup (hx : Good X) (hy : Good Y) : Good (X ⊔ Y) := by
  simpa [S.tape.act_one] using (H.grade hx hy Op.good_one).2

theorem view_inf (s) (hx : Good X) (hy : Good Y) :
    view s (X ⊓ Y) = view s X ⊓ view s Y := by
  simpa [S.tape.act_one] using (H.show_grade s hx hy Op.good_one).1

theorem view_sup (s) (hx : Good X) (hy : Good Y) :
    view s (X ⊔ Y) = view s X ⊔ view s Y := by
  simpa [S.tape.act_one] using (H.show_grade s hx hy Op.good_one).2

theorem len_view (s) (hx : Good X) : len (view s X) = s.val.width * len X := by
  rw [(H.split s hx).len]
  simp only [H.len_branch s _ hx, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, D.card_br]
  field_simp [D.g_pos.ne']


theorem view_bot (s) : view s ⊥ = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [H.len_view s H.bot, len_bot, len_bot, mul_zero]

theorem view_top (s) : view s ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [H.len_view s H.top, show len (⊤ : S.tape.Cut) = 1 from S.tape.total_cut, mul_one]
  exact (S.slot_vol s).symm

theorem gap_view (s) (hx : Good X) (hy : Good Y) :
    gap (view s X) (view s Y) = s.val.width * gap X Y := by
  rw [gap,gap,← H.view_inf s hx hy,H.len_view s hx,H.len_view s (H.inf hx hy),mul_sub]

theorem view_le_view (s) (hx : Good X) (hy : Good Y) :
    view s X ≤ view s Y ↔ X ≤ Y := by
  rw [← gap_eq_zero, H.gap_view s hx hy, mul_eq_zero, or_iff_right s.val.width_pos.ne',
    gap_eq_zero]

theorem monotoneOn (s) : MonotoneOn (view s) {X | Good X} :=
  fun _ hx _ hy => (H.view_le_view s hx hy).mpr

theorem dist_view (s) (hx : Good X) (hy : Good Y) :
    dist (view s X) (view s Y) = s.val.width * dist X Y := by
  rw [dist_eq_d1,dist_eq_d1,d1_eq,d1_eq,mul_add,H.gap_view s hx hy,H.gap_view s hy hx]

theorem lipschitzOn (s) :
    LipschitzOnWith ⟨s.val.width,s.val.width_pos.le⟩ (view s) {X | Good X} :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => (H.dist_view s hx hy).le


theorem continuousOn (s) : ContinuousOn (view s) {X | Good X} :=
  (H.lipschitzOn s).continuousOn

private theorem view_map_good (s) (hx : Good X) (h : T.Good D.n) :
    view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (view s X) := by
  simpa [H.view_bot] using (H.show_grade s hx H.bot h).2

private theorem view_comap_good (s) (hy : Good Y) (h : T.Good D.n) :
    view s ((S.tape.act T).comap Y) = ((S.slot s).vert T).comap (view s Y) := by
  simpa [H.view_top] using (H.show_grade s H.top hy h).1

theorem scalar {a : NSA.Hy D.K} (ha : a ≠ 0) (hr : (Op.scalar a : D.R).Rat D.n)
    (hx : Good X) :
    (S.tape.act (Op.scalar a)).map X = X ∧ (S.tape.act (Op.scalar a)).comap X = X := by
  have h : (S.tape.act (Op.scalar a)).map X ≤ X :=
    S.tape.stable_scalar hr (Op.scalar_scalar _) (H.adm hx)
  have hi : (S.tape.act (Op.scalar a⁻¹)).map X ≤ X :=
    S.tape.stable_scalar hr.inv (Op.scalar_scalar _) (H.adm hx)
  constructor
  · refine h.antisymm ?_
    have e := (S.tape.act (Op.scalar a)).map_mono hi
    rwa [← Obj.Hom.mul_map, ← S.tape.act_mul hr hr.inv, ← Op.scalar_mul,
      mul_inv_cancel₀ ha, Op.scalar_one, S.tape.act_one, Obj.Hom.one_map] at e

  · refine le_antisymm ?_ (Obj.Hom.gc _ _ _ |>.mp h)
    have e := (S.tape.act (Op.scalar a)).comap_mono (Obj.Hom.gc _ _ _ |>.mp hi)
    rwa [← Obj.Hom.mul_comap, ← S.tape.act_mul hr.inv hr, ← Op.scalar_mul,
      inv_mul_cancel₀ ha, Op.scalar_one, S.tape.act_one, Obj.Hom.one_comap] at e

theorem map (hx : Good X) (h : T.Rat D.n) : Good ((S.tape.act T).map X) := by
  obtain ⟨a,ha,hg,hga⟩ := h
  have h : T.Rat D.n := ⟨_,ha,hg,hga⟩
  have e := (H.grade hx H.bot hga).2
  rwa [sup_bot_eq,(Op.scalar_commute a T).eq,S.tape.act_mul h hg.rat,
    Obj.Hom.mul_map,(H.scalar ha hg.rat hx).1] at e

theorem comap (hy : Good Y) (h : T.Rat D.n) : Good ((S.tape.act T).comap Y) := by
  obtain ⟨a,ha,hg,hga⟩ := h
  have h : T.Rat D.n := ⟨_,ha,hg,hga⟩
  have e := (H.grade H.top hy hga).1
  rwa [top_inf_eq,S.tape.act_mul hg.rat h,Obj.Hom.mul_comap,(H.scalar ha hg.rat hy).2] at e


theorem view_map (s) (hx : Good X) (h : T.Rat D.n) :
    view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (view s X) := by
  obtain ⟨a,ha,hg,hga⟩ := h
  have h : T.Rat D.n := ⟨_,ha,hg,hga⟩
  have e := H.view_map_good s hx hga
  rwa [(Op.scalar_commute a T).eq,S.tape.act_mul h hg.rat,(S.slot s).vert_mul h hg.rat,
    Obj.Hom.mul_map,Obj.Hom.mul_map, ← H.view_map_good s hx hg,(H.scalar ha hg.rat hx).1] at e

theorem view_comap (s) (hy : Good Y) (h : T.Rat D.n) :
    view s ((S.tape.act T).comap Y) = ((S.slot s).vert T).comap (view s Y) := by
  obtain ⟨a,ha,hg,hga⟩ := h
  have h : T.Rat D.n := ⟨_,ha,hg,hga⟩
  have e := H.view_comap_good s hy hga
  rwa [S.tape.act_mul hg.rat h,(S.slot s).vert_mul hg.rat h,
    Obj.Hom.mul_comap,Obj.Hom.mul_comap, ← H.view_comap_good s hy hg,
    (H.scalar ha hg.rat hy).2] at e

theorem stable_view_iff (s) (hx : Good X) (h : T.Rat D.n) :
    ((S.slot s).vert T).Stable (view s X) ↔ S.tape.Stable T X := by
  rw [Obj.Hom.Stable, ← H.view_map s hx h, H.view_le_view s (H.map hx h) hx]; rfl


theorem stable_view_scalar (s) (hx : Good X) (h : T.Rat D.n) (hT : T.Scalar) :
    ((S.slot s).vert T).Stable (view s X) :=
  (H.stable_view_iff s hx h).mpr (S.tape.stable_scalar h hT (H.adm hx))

theorem stable_view (s) (hx : Good X) : (S.slot s).Stable (view s X) :=
  fun _ _ => H.stable_view_scalar s hx (D.rat_pow ..) (D.scalar_pow ..)

theorem stable_view_bop (s) (hx : Good X) {T : D.Bop} (h : T.Rat)
    (k : ∀ σ, S.tape.Stable (T σ) X) :
    ((S.slot s).act T).Stable (view s X) := by
  apply (S.slot s).branch_le_imp_le
  intro σ
  rw [(S.slot s).branch_act σ h]
  exact (((S.slot s).vert (T σ)).map_mono (H.split s hx σ)).trans
    ((H.stable_view_iff s hx (h σ)).mpr (k σ))

end Core
end Square


namespace FS

variable (S : FS D)

@[simp] theorem good_bot : S.Good ⊥ := S.tie.bot
@[simp] theorem good_top : S.Good ⊤ := S.tie.top

theorem closed_good : IsClosed {X | S.Good X} := S.tie.closed

@[simp] theorem view_bot (s) : S.view s ⊥ = ⊥ := S.tie.view_bot s
@[simp] theorem view_top (s) : S.view s ⊤ = ⊤ := S.tie.view_top s

variable {S} {X Y : S.tape.Cut} {T : D.R}

namespace Good

theorem inf (h : S.Good X) (k : S.Good Y) : S.Good (X ⊓ Y) := S.tie.inf h k
theorem sup (h : S.Good X) (k : S.Good Y) : S.Good (X ⊔ Y) := S.tie.sup h k

theorem map (h : S.Good X) (k : T.Rat D.n) : S.Good ((S.tape.act T).map X) :=
  S.tie.map h k

theorem comap (h : S.Good X) (k : T.Rat D.n) : S.Good ((S.tape.act T).comap X) :=
  S.tie.comap h k

theorem adm (h : S.Good X) : S.tape.Adm X := S.tie.adm h

theorem dense (h : S.Good X) : X ∈ closure {Y | S.Fine Y} :=
  by
    refine closure_mono ?_ (S.tie.dense h)
    exact fun _ h => ⟨h.1,h.2⟩

end Good

theorem Fine.adm (h : S.Fine X) : S.tape.Adm X := h.good.adm

end FS
end OAI.NumberTheory.ShaFiniteness

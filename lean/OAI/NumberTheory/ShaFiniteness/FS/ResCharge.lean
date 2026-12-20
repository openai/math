module

public import OAI.NumberTheory.ShaFiniteness.FS.Eval
public import OAI.NumberTheory.ShaFiniteness.FS.Charged
public import OAI.NumberTheory.ShaFiniteness.FS.ResFee

/-!
# Restriction after charging
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS

variable {S : FS D} {B : S.tape.Hist} {X : S.tape.Cut} {a w : ℝ}

variable {s t : S.menu}

theorem res_guard (h : t.val.Thin s.val) {m : Move D.K S.tape.Cut} (hm : S.Good m.X) (u) :
    (S.res s t).map (S.guard S.view s m u) = S.guard S.view t m u := by
  unfold Square.guard BAction.pr Stage.Obj.Hom.range
  rw [Stage.Obj.Hom.map_sup,hm.res_view h, ← Stage.Obj.Hom.comp_map,
    S.res_act h (D.rat_proj _),Stage.Obj.Hom.comp_map,Stage.Obj.Hom.map_top,
    Stage.Obj.Hom.range_eq_top.mpr (S.res_surjective h)]

namespace Valid

variable (H : S.Valid B) (h : t.val.Thin s.val)
include H h

theorem rhot_bases (u) : (S.rhot s t u).Sends (S.bases B s u) (S.bases B t u) :=
  S.sends_adjust S.view (S.inter_res h) (S.rsync h 0 0 u)
    (fun m hm => (S.res_guard h (H.good m hm) u).le) (S.rhot_base h u)

theorem rhot_enfs (u) : (S.rhot s t u).Sends (S.enfs B s u) (S.enfs B t u) :=
  S.sends_adjust S.view (S.inter_res h) (S.rsync h 0 0 u)
    (fun m hm => (S.res_guard h (H.good m hm) u).le) (S.rhot_enf h u)


theorem spec_res_charged (w w' u) :
    (S.charged B s w).Spec (S.charged B t w') (S.res s t) u (S.rhot s t u) :=
  ⟨S.rsync h w w' u,H.rhot_bases h u⟩

theorem fee_res_charged {w w' k} :
    (S.charged B s w).Fee (S.charged B t w') (S.res s t) k ↔
      ((S.slot s).can w).Fee ((S.slot t).can w') (S.res s t) k :=
  Bundle.fee_modify_iff (A := (S.slot s).can w) (B := (S.slot t).can w')
    _ _ (S.bases_fin B s) (S.bases_fin B t)
    (fun u => .inr ⟨_,S.spec_res h w w' u,H.rhot_bases h u⟩)


theorem spec_res_apart (w w' u) :
    (S.apart B s w).Spec (S.apart B t w') (S.res s t) u (S.rhot s t u) :=
  ⟨S.rsync h w w' u,H.rhot_enfs h u⟩

theorem fee_res_apart {w w' k} :
    (S.apart B s w).Fee (S.apart B t w') (S.res s t) k ↔
      ((S.slot s).can w).Fee ((S.slot t).can w') (S.res s t) k :=
  Bundle.fee_modify_iff (A := (S.slot s).can w) (B := (S.slot t).can w')
    _ _ (S.enfs_fin B s) (S.enfs_fin B t)
    (fun u => .inr ⟨_,S.spec_res h w w' u,H.rhot_enfs h u⟩)

end Valid
end FS
end OAI.NumberTheory.ShaFiniteness

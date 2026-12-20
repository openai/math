module

public import OAI.NumberTheory.ShaFiniteness.FS.Adjust

/-!
# Charged plate

The slot after charging still satisfies all plate properties.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

theorem good_charged (w) {X} :
    (S.chargedWith view B s w).Good X ↔ (S.slot s).Good X :=
  (Bundle.good_modify _).trans ((S.slot s).good_can _)

theorem good_apart (w) {X} :
    (S.apartWith view B s w).Good X ↔ (S.slot s).Good X :=
  (Bundle.good_modify _).trans ((S.slot s).good_sep _)

theorem rational_charged {T : D.Bop} (ht : T.Rat) (w w') :
    (S.chargedWith view B s w).Rational (S.chargedWith view B s w') ((S.slot s).act T) :=
  (Bundle.rational_modify_iff ((S.slot s).can w) ((S.slot s).can w')).mpr
    ((S.full s).rational ht w w')

theorem rational_apart {T : D.Bop} (ht : T.Rat) (w w') :
    (S.apartWith view B s w).Rational (S.apartWith view B s w') ((S.slot s).act T) :=
  (Bundle.rational_modify_iff ((S.slot s).sep w) ((S.slot s).sep w')).mpr
    ((S.full s).rational_sep ht w w')


namespace Current

variable {Good : S.tape.Cut → Prop}
variable {S view B} (H : S.Current Good view B)
include H

variable {T : D.Bop}


theorem fee_charged_iff (ht : T.Rat) (h : ∀ u, S.Honors B u T)
    (hi : ∀ u : FinPlace D.K, Unram D.K u.1 → T.IntegralAt u.2) {w w' k} :
    (S.chargedWith view B s w).Fee (S.chargedWith view B s w') ((S.slot s).act T) k ↔
    ((S.slot s).can w).Fee ((S.slot s).can w') ((S.slot s).act T) k := by
  unfold chargedWith
  rw [Bundle.fee_modify_iff]
  intro u
  by_cases hu : Unram D.K u.1
  · exact .inr ⟨_,⟨(S.slot s).sync ht w w' u,
      (S.full s).sends_base_unram ht hu (hi u hu)⟩,
      H.sends_bases_unram s ht (h u) hu (hi u hu)⟩
  · exact .inl ⟨H.bases_ram s hu,H.bases_ram s hu⟩

theorem fee_apart_iff (ht : T.Rat) (h : ∀ u, S.Honors B u T)
    (hi : ∀ u : FinPlace D.K, Unram D.K u.1 → T.IntegralAt u.2) {w w' k} :
    (S.apartWith view B s w).Fee (S.apartWith view B s w') ((S.slot s).act T) k ↔
    ((S.slot s).sep w).Fee ((S.slot s).sep w') ((S.slot s).act T) k := by
  unfold apartWith
  rw [Bundle.fee_modify_iff]
  intro u
  by_cases hu : Unram D.K u.1
  · exact .inr ⟨_,⟨(S.slot s).sync ht w w' u,
      (S.full s).enf_maps ht u (hi u hu)⟩,
      H.sends_enfs s ht (h u) (hi u hu)⟩
  · exact .inl ⟨H.enfs_ram s hu,H.enfs_ram s hu⟩

theorem integral_vert {T : D.R} (ht : T.Good D.n) (h : B.On (S.tape.Stable T))
    {w w'} (hw : w + T.cost D.n ≤ w') :
    (S.chargedWith view B s w).Integral (S.chargedWith view B s w') ((S.slot s).vert T) :=
  (H.fee_charged_iff s (D.good_lift ht).rat (S.honors_lift h)
    (fun _ _ => (D.good_lift ht).integralAt _)).mpr
      ((S.full s).integral ht w w' hw)

theorem integral_apart (ht : T.Good) (h : ∀ u, S.Honors B u T) {c} (hc : T.Costs c)
    {w w'} (hw : w + c ≤ w') :
    (S.apartWith view B s w).Integral (S.apartWith view B s w') ((S.slot s).act T) :=
  (H.fee_apart_iff s ht.rat h (fun _ _ => ht.integralAt _)).mpr
    ((S.full s).integral_sep ht hc hw)

theorem integral_pr (σ w) :
    (S.apartWith view B s w).Integral (S.apartWith view B s w) ((S.slot s).pr {σ}) :=
  (H.fee_apart_iff s (D.good_proj _).rat (H.honors_proj _)
    (fun _ _ => (D.good_proj _).integralAt _)).mpr
    ((S.full s).integral_pr σ w)


omit H in
theorem fee_id (w w') :
    (S.chargedWith view B s w).Fee (S.chargedWith view B s w') (S.slot s).obj.id
      (max (w - w') 0 * (S.slot s).capacity) :=
  ((S.slot s).fee_id w w').modify _ _ (S.bases_fin view B s) (S.bases_fin view B s)
    (fun u => ⟨_,⟨(S.slot s).sync_id u w w',fun _ h => h⟩,fun _ h => h⟩)

theorem pow_pos (u) {d} (hd : 0 ≤ d) :
    ((S.slot s).power u d).Sends (S.basesWith view B s u) (S.basesWith view B s u) :=
  H.hot_adjust s (D.rat_lift (D.rat_pow ..)) (H.honors_pow _ _ _)
    ((S.slot s).pow_pos u hd)

theorem shift_pos (u) {d} (hd : 0 ≤ d) :
    (S.slot s).shift u d (S.basesWith view B s u) ≤ S.basesWith view B s u :=
  ((S.slot s).shift_le u).mpr (H.pow_pos s u hd)

/-- Plate on a charged slot. -/
@[implicit_reducible]
def plate : Plate D S.W s.val where
  toFace := (S.slot s).reset (S.basesWith view B s)
  toBAction := (S.slot s).toBAction
  coat w := (S.chargedWith view B s w).coat
  enf := S.enfsWith view B s
  enf_fin := ((S.enfs_fin view B s).and (S.bases_fin view B s)).mono
    (fun _ h => h.1.trans h.2.symm)
  hot := (S.slot s).hot
  sync ht w w' u := (S.slot s).sync ht w w' u
  pow_pos := H.pow_pos s
  pow_lo u d := H.sends_down s (D.rat_lift (D.rat_pow ..)) (H.honors_pow _ _ _)
    ((S.slot s).pow_lo u d)
  calibrated := ⟨(S.slot s).stable_top,(S.slot s).calibrated.eq⟩
  fee_id := fee_id s
  fee_pow q w w' d hd hw :=
    H.integral_vert s (D.good_pow q hd) (H.adm.imp (fun _ =>
      S.tape.stable_scalar (D.rat_pow ..) (D.scalar_pow ..)))
      (show w + (D.pow q d).cost D.n ≤ w' by rwa [D.cost_pow q hd])
  pow_other u _ hq d := H.hot_adjust s (D.rat_lift (D.rat_pow ..)) (H.honors_pow _ _ _)
    ((S.slot s).pow_other u hq d)
  le_enf := S.bases_le_enfs view B s
  ram u := (S.adjust_down view B s u _ _).ge.trans (S.adjust_mono view B s u ((S.slot s).ram u))


theorem plate_can (w) : (H.plate s).can w = S.chargedWith view B s w := rfl
theorem plate_sep (w) : (H.plate s).sep w = S.apartWith view B s w := rfl
theorem plate_rate (u) : (H.plate s).rate u = (S.slot s).rate u := rfl

theorem capacity : (H.plate s).capacity = s.val.nu := by
  change s.val.rate * (S.slot s).obj.vol = _
  rw [S.slot_vol, s.val.rate_mul]

theorem plate_cal {X : (S.slot s).obj.Cut} :
    (H.plate s).Cal X ↔ (S.slot s).Cal X :=
  ⟨fun h => ⟨h.stable,h.eq⟩,fun h => ⟨h.stable,h.eq⟩⟩

theorem plate_good {X : (S.slot s).obj.Cut} :
    (H.plate s).Good X ↔ (S.slot s).Good X :=
  S.good_charged view B s 0

end Current
end Square

namespace FS

abbrev Valid.plate {S : FS D} {B} (H : S.Valid B) (s : S.menu) : Plate D S.W s.val :=
  H.current.plate s

theorem good_charged (S : FS D) (B s w) {X} :
    (S.charged B s w).Good X ↔ (S.slot s).Good X :=
  S.toSquare.good_charged S.view B s w

theorem good_apart (S : FS D) (B s w) {X} :
    (S.apart B s w).Good X ↔ (S.slot s).Good X :=
  S.toSquare.good_apart S.view B s w

end FS
end OAI.NumberTheory.ShaFiniteness

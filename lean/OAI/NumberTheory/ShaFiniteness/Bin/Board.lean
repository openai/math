module
public import OAI.NumberTheory.ShaFiniteness.Bin.Span
public import OAI.NumberTheory.ShaFiniteness.Bin.Stable
public import OAI.NumberTheory.ShaFiniteness.Bin.Rename

/-!
# Remnant slot action
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin.Respects
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  (h : b.Respects e) (s : S.menu)
variable {T : D.Bop}
include h

theorem stable_vLo (k : T.Rat) : ((S.slot s).act (D.rename e T)).Stable (b.vLo s) :=
  S.tie.stable_view_bop s b.fine_lo.good (k.rename h.inj)
    (fun σ => h.stable_rename_lo (k σ))

theorem stable_vHi (k : T.Rat) : ((S.slot s).act (D.rename e T)).Stable (b.vHi s) :=
  S.tie.stable_view_bop s b.fine_hi.good (k.rename h.inj)
    (fun σ => h.stable_rename_hi (k σ))

theorem stable_vLo_vert {F : D.R} (k : F.Rat D.n) :
    ((S.slot s).vert (Op.rename e F)).Stable (b.vLo s) :=
  h.stable_vLo s (D.rat_lift k)

theorem stable_vHi_vert {F : D.R} (k : F.Rat D.n) :
    ((S.slot s).vert (Op.rename e F)).Stable (b.vHi s) :=
  h.stable_vHi s (D.rat_lift k)

theorem honors_rename (k : T.Rat) (u) : S.Honors b.H u (D.rename e T) :=
  fun m hm σ _ => h.stable_rename (k σ) m hm

theorem carries_rLo (k : T.Rat) (u) :
    ((S.slot s).hot u (D.rename e T)).Carries (b.rLo s u) (b.rLo s u) :=
  (S.slot s).carries u (k.rename h.inj) (h.stable_vLo s k)

theorem carries_rHi (k : T.Rat) (u) :
    ((S.slot s).hot u (D.rename e T)).Carries (b.rHi s u) (b.rHi s u) :=
  (S.slot s).carries u (k.rename h.inj) (h.stable_vHi s k)

theorem sends_patch (k : T.Rat) (u) {L K : ((S.slot s).loc u).Lat}
    (hs : ((S.slot s).hot u (D.rename e T)).Sends L K) :
    (b.patchHot s s u ((S.slot s).hot u (D.rename e T))).Sends (b.ind s u L) (b.ind s u K) :=
  hs.patch _ _ (h.carries_rLo s k u) (h.carries_rHi s k u)

omit h
@[implicit_reducible] def board : Board D S.W s.val where
  toFace := b.spanFace s
  coat w := (b.span s w).coat
  act T := b.patch s s ((S.slot s).act (D.rename e T))
  act_one := by rw [map_one,BAction.act_one,patch,Hom.patch_one]
  act_add k l := by
    rw [map_add,(S.slot s).act_add (k.rename h.inj) (l.rename h.inj)]
    exact Hom.patch_add (h.stable_vLo s k) (h.stable_vHi s k)
      (h.stable_vLo s l) (h.stable_vHi s l)
  act_mul k l := by
    rw [map_mul,(S.slot s).act_mul (k.rename h.inj) (l.rename h.inj)]
    exact Hom.patch_mul (h.stable_vLo s k) (h.stable_vHi s k)
      (h.stable_vLo s l) (h.stable_vHi s l)
  enf u := b.ind s u (S.enfs b.H s u)
  enf_fin := (b.valid.plate s).enf_fin.mono (fun u => congrArg (b.ind s u))
  hot u T := b.patchHot s s u ((S.slot s).hot u (D.rename e T))
  sync k w w' u := b.sync_patch s s w w' u (h.stable_vLo s k) (h.stable_vHi s k)
    ((b.valid.plate s).sync (k.rename h.inj) _ _ u)
  pow_pos u _ hd := h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
    (by rw [D.rename_pow]; exact (b.valid.plate s).pow_pos u hd)
  pow_lo u d := by
    change Tower.Hom.Sends _ _ ((b.ind s u (S.bases b.H s u)).down _)
    rw [ind,← Tower.Sub.intervalLat_down]
    exact h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
      (by rw [D.rename_pow]; exact (b.valid.plate s).pow_lo u d)

end OAI.NumberTheory.ShaFiniteness.FS.Bin.Respects

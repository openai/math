module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseUnram
public import OAI.NumberTheory.ShaFiniteness.Initial.BriefChange
public import OAI.NumberTheory.ShaFiniteness.Initial.WarmRange
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Shrink
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
# Realization of slot tiles

Use the portal on the separated slots, keeping their footprints
independent of the width. Then realize the canonical sublattices by
short shrink.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


namespace Port
variable (u : Port) (s : Stamp)

abbrev canSlot (w : ℝ) := u.z.slot (lip s) (std w) .canon
abbrev sepSlot (w : ℝ) := u.z.slot (lip s) (std w) .sep
abbrev turn (p) := u.z.changeY (lip s) p .canon .sep

theorem short (w) : RC.ShortShrink (u.sepSlot s w) (u.canSlot s w) (u.turn s) := by
  have hs := u.lip_live s
  have fin : Set.Finite {p | ¬ Unram u.d.K p} := cofinite_unram u.d.K
  refine .mk' (u.z.slot_shrink hs _ u.z.worn_canon u.z.worn_sep (u.z.under_sep _))
    (u.brief_changeY s) fin.toFinset ?_
  intro p hp k
  rcases u.escape p with ⟨q,n,e⟩|h
  · exact (k q (fin.mem_toFinset.mpr n) e).elim
  have has : u.z.Has p := u.z.roof.pays_subset hp
  have e := u.z.changeY_comp hs has u.z.valid_sep u.z.valid_canon u.z.valid_sep
    (u.fade _ _ h) (u.z.under_sep _ p has)
  rw [u.z.changeY_self hs has u.z.valid_sep] at e
  apply Hom.Surjective.range
  intro _ a
  refine ⟨u.z.changeY (lip s) p .sep .canon a, ?_⟩
  have z := Hom.congr e a
  erw [Hom.comp_apply, Hom.id_apply] at z
  exact z

theorem fits_sep (w) : RC.Fits (u.sepSlot s w) :=
  (u.fits_can s w).larger u.rc (u.short s w)

theorem cost {A B : u.W.Bundle} (w w') (l : u.rc.Link (u.canSlot s w) A)
    (m : u.rc.Link (u.canSlot s w') B) :
    A.Fee B (l.cold.map m.cold (Hom.id _)) (max (w-w') 0 * s.nu) := by
  have b := (u.z.slot_price_width (u.lip_live s) (x := std w) (y := std w')
    (by trop) (by trop) u.z.worn_canon).pole
  rw [Play.lip_nu, max_comm, show max (std w - std w' : ℝˢ) 0 * std s.nu =
    std (max (w-w') 0 * s.nu) by standardize; rfl] at b
  unfold canSlot at *
  exact l.fee m _ (by rtrop only [b])

theorem depth {A : u.W.Bundle} (l : u.rc.Link (u.sepSlot s 0) A) (v) :
    (A.base v).down (s.ram u.d v.1) ≤ l.shrinkBases (u.turn s) v := by
  apply Tile.down_le
  intro w h
  rw [← l.base v, ← RC.Heat.Link.base_down _ ((s.ram_nonneg ..).trans h.le)]
  apply RC.Heat.Link.lat_le _ (RC.brief_rollIm _ (HasSt.ofReal _ _).bdd)
  rw [← Scale.res_std]
  exact u.range_changeY s v.1 h

def seedAt {F : u.W.Face} (a : u.rc.Seed (u.sepSlot s 0) F) (w) :
    u.rc.Seed (u.sepSlot s w) F where
  cold := a.cold
  hot := a.hot
  fits := u.fits_sep s w
  base := a.base
  red v U := by
    have e : (u.sepSlot s w).red (std v.1) = (u.sepSlot s 0).red (std v.1) :=
      (u.z.slot_red (M := .sep) (u.lip_live s) (u.has v.1) _ u.z.valid_sep).trans
        (u.z.slot_red (M := .sep) (u.lip_live s) (u.has v.1) _ u.z.valid_sep).symm
    rw [e]; exact fun {_ _} b c => a.red v U b c

theorem tile_of_seed {F : u.W.Face} (a : u.rc.Seed (u.sepSlot s 0) F) :
    Nonempty (Tile u s) := by
  let l w := u.rc.link (u.seedAt s a w)
  let B w := (l w).shrunk (u.short s w)
  let m w := (l w).shrink (u.short s w)
  refine ⟨{
    toFace := (B 0).face
    coat := fun w => (B w).coat
    enf := F.base
    near := ((l 0).shrink_near (u.short s 0)).mono (fun _ h => h.symm)
    le_enf := ?_
    ram := u.depth s (l 0)
    fee_id := ?_
    cold := a.cold
    hot := (m 0).hot
    deep := a.hot
    changeY := (l 0).shrink_map (u.short s 0)
    can_wire := fun w => ⟨m w,rfl,rfl⟩
    sep_wire := fun w => ⟨l w,rfl,rfl⟩
  }⟩
  · intro v
    rw [← a.base v]
    exact (a.hot v).lat_le_base (u.brief_changeY s v.1)
  · intro w w'
    change (B w).Fee (B w') F.obj.id _
    rw [← a.cold.map_id]
    exact u.cost s w w' (m w) (m w')

theorem has_tile : Nonempty (Tile u s) :=
  u.tile_of_seed s (u.rc.origin _ (u.fits_sep s 0))

end Port

theorem Play.world [RCPortalTheory] (u : Play) : ∃ v : World, v.toPlay = u := by
  obtain ⟨v,rfl⟩ := u.port
  exact ⟨⟨v, fun s => Classical.choice (v.has_tile s)⟩,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init

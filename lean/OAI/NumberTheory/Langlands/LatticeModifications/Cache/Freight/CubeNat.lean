module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Uncuff
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.ReleaseOps

/-! # Strict (not just ae) cube naturality -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p p' q q' r r' : Batch M.N}

private theorem stackup
    {a : Tape M p q} {a' : Tape M p' q'} {b : Tape M q r} {b' : Tape M q' r'}
    {f : Tape M p p'} {g : Tape M q q'} {h : Tape M r r'}
    (top : a.seq g = f.seq a') (bot : b.seq h = g.seq b') :
    (a.seq b).seq h = f.seq (a'.seq b') := by
  rw [Tape.assoc, bot, ← Tape.assoc, top, Tape.assoc]

private theorem invert
    {a : Rib p q} {a' : Rib p' q'} {f : Tape M p p'} {g : Tape M q q'}
    (h : a.band.seq g = f.seq a'.band) :
    a.symm.band.seq f = g.seq a'.symm.band := by
  rw [Rib.band_symm, Rib.band_symm]
  simpa using congrArg (fun t => (a.rewind.seq t).seq a'.rewind) h.symm

private theorem alongL
    {a : Tape M p q} {a' : Tape M p' q'} {f : Tape M p p'} {g : Tape M q q'}
    (h : a.seq g = f.seq a') :
    (a.wl r).seq (g.wl r) = (f.wl r).seq (a'.wl r) := by
  rw [← Tape.wl_seq, h, Tape.wl_seq]

private theorem alongR
    {a : Tape M p q} {a' : Tape M p' q'} {f : Tape M p p'} {g : Tape M q q'}
    (h : a.seq g = f.seq a') :
    (a.wr r).seq (g.wr r) = (f.wr r).seq (a'.wr r) := by
  rw [← Tape.wr_seq, h, Tape.wr_seq]

variable {s s' v v' x x' : Batch M.N}

open Rib

theorem shiftR_p (f : Tape M p p') (s v x) :
    ((shiftR p s v x).band).seq (f.wl (stack s v x)) =
      (((f.wl v).wl s).wr x).seq ((shiftR p' s v x).band) := by
  simp only [shiftR, band_trans, band_wl, band_wr]
  exact stackup (alongR (invert (band_assoc_right _ _ _))) <|
    stackup (band_assoc_mid _ _ _) <|
      stackup (alongL (band_braid_left _ _)) (invert (band_assoc_right _ _ _))

theorem shiftR_s (f : Tape M s s') (p v x) :
    ((shiftR p s v x).band).seq (((f.wr v).wr x).wr p) =
      ((f.wr (v.mul p)).wr x).seq ((shiftR p s' v x).band) := by
  simp only [shiftR, band_trans, band_wl, band_wr]
  exact stackup (alongR (invert (band_assoc_left _ _ _))) <|
    stackup (band_assoc_left _ _ _) <|
      stackup (Rib.clear_band _ |>.right _ |>.symm) (invert (band_assoc_left _ _ _))

theorem shiftR_v (f : Tape M v v') (p s x) :
    ((shiftR p s v x).band).seq (((f.wl s).wr x).wr p) =
      (((f.wr p).wl s).wr x).seq ((shiftR p s v' x).band) := by
  simp only [shiftR, band_trans, band_wl, band_wr]
  exact stackup (alongR (invert (band_assoc_mid _ _ _))) <|
    stackup (band_assoc_left _ _ _) <|
      stackup (Rib.clear_band _ |>.right _ |>.symm) (invert (band_assoc_left _ _ _))

theorem shiftR_x (f : Tape M x x') (p s v) :
    ((shiftR p s v x).band).seq ((f.wl (s.mul v)).wr p) =
      (f.wl (s.mul (v.mul p))).seq ((shiftR p s v x').band) := by
  simp only [shiftR, band_trans, band_wl, band_wr]
  exact stackup (Rib.clear_band _ |>.left _) <|
    stackup (band_assoc_right _ _ _) <|
      stackup (alongL (band_braid_right _ _)) (invert (band_assoc_mid _ _ _))

variable (d : Bool)

theorem orient_p (f : Tape M p p') (v) :
    ((orient d p v).band).seq (static d f v) =
      (f.wl v).seq ((orient d p' v).band) := by
  cases d
  · exact band_braid_right v f
  · simp [orient, joint, band_refl, static]

theorem orient_v (f : Tape M v v') (p) :
    ((orient d p v).band).seq (dyn d p f) =
      (f.wr p).seq ((orient d p v').band) := by
  cases d
  · exact band_braid_left f p
  · simp [orient, joint, band_refl, dyn]

theorem shuffle_p (f : Tape M p p') (s v x) :
    ((shuffle d p s v x).band).seq (static d f (stack s v x)) =
      (((static d f v).wl s).wr x).seq ((shuffle d p' s v x).band) := by
  simp only [shuffle, band_trans, band_wl, band_wr]
  exact stackup (alongR (alongL (invert (orient_p ..)))) <|
    stackup (shiftR_p ..) (orient_p ..)

theorem shuffle_s (f : Tape M s s') (p v x) :
    ((shuffle d p s v x).band).seq (dyn d p ((f.wr v).wr x)) =
      ((f.wr (joint d p v)).wr x).seq ((shuffle d p s' v x).band) := by
  simp only [shuffle, band_trans, band_wl, band_wr]
  exact stackup (alongR (Rib.clear_band _ |>.right _ |>.symm)) <|
    stackup (shiftR_s ..) (orient_v ..)

theorem shuffle_v (f : Tape M v v') (p s x) :
    ((shuffle d p s v x).band).seq (dyn d p ((f.wl s).wr x)) =
      (((dyn d p f).wl s).wr x).seq ((shuffle d p s v' x).band) := by
  simp only [shuffle, band_trans, band_wl, band_wr]
  exact stackup (alongR (alongL (invert (orient_v ..)))) <|
    stackup (shiftR_v ..) (orient_v ..)

theorem shuffle_x (f : Tape M x x') (p s v) :
    ((shuffle d p s v x).band).seq (dyn d p (f.wl (s.mul v))) =
      (f.wl (s.mul (joint d p v))).seq ((shuffle d p s v x').band) := by
  simp only [shuffle, band_trans, band_wl, band_wr]
  exact stackup ((Rib.clear_band _).wl _ |>.left _) <|
    stackup (shiftR_x ..) (orient_v ..)

theorem ship_clear (p v : Batch M.N) : (ship d p v).Clear :=
  ((Tape.clear_release p).wl _).seq (Rib.clear_band _)

theorem dock_clear (p : Batch M.N) (v) : (dock d p v).Clear :=
  (Rib.clear_band _).seq (ship_clear _ _ _)

theorem ship_p (f : Tape M p p') (v) :
    (ship d p v).seq (static d f v) =
      ((Tape.liftCap M f.fire).wl v).seq (ship d p' v) := by
  exact stackup (alongL (Tape.release_nat f).symm) (orient_p ..)

theorem ship_v (f : Tape M v v') (p) :
    (ship d p v).seq (dyn d p f) =
      (f.wr (cargo p)).seq (ship d p v') := by
  exact stackup ((Tape.clear_release p).right f).symm (orient_v ..)

theorem dock_toll (f : Tape M p p') (g) :
    (dock d p g).seq (static d f g.box) =
      (toll f g).tape.seq (dock d p' g) :=
  stackup (uncuff_liftCap _ _) (ship_p ..)

theorem dock_haul (p) {g g'} (f : Shoot M g g') :
    (dock d p g).seq (dyn d p f.tape) =
      (haul p f).tape.seq (dock d p g') :=
  stackup (uncuff_whisk _ _) (ship_v ..)

theorem banner_clear (p s : Batch M.N) (v x) : (banner d p s v x).Clear :=
  (((ship_clear _ _ _).wl _).wr _).seq (Rib.clear_band _)

theorem banner_p (f : Tape M p p') (s v x) :
    (banner d p s v x).seq (static d f (stack s v x)) =
      ((((Tape.liftCap M f.fire).wl v).wl s).wr x).seq (banner d p' s v x) := by
  exact stackup (alongR (alongL (ship_p ..))) (shuffle_p ..)

theorem banner_s (f : Tape M s s') (p v x) :
    (banner d p s v x).seq (dyn d p ((f.wr v).wr x)) =
      ((f.wr (v.mul (cargo p))).wr x).seq (banner d p s' v x) := by
  exact stackup (alongR (ship_clear _ _ _ |>.right _ |>.symm)) (shuffle_s ..)

theorem banner_v (f : Tape M v v') (p s x) :
    (banner d p s v x).seq (dyn d p ((f.wl s).wr x)) =
      (((f.wr (cargo p)).wl s).wr x).seq (banner d p s v' x) := by
  exact stackup (alongR (alongL (ship_v ..))) (shuffle_v ..)

theorem banner_x (f : Tape M x x') (p s v) :
    (banner d p s v x).seq (dyn d p (f.wl (s.mul v))) =
      (f.wl (s.mul (v.mul (cargo p)))).seq (banner d p s v x') := by
  exact stackup ((ship_clear _ _ _).wl _ |>.left _) (shuffle_x ..)

theorem cube_clear (p s : Batch M.N) (v x) : (cube d p s v x).Clear :=
  (((dock_clear _ _ _).wl _).wr _).seq (Rib.clear_band _)

theorem cube_p (f : Tape M p p') (s v x) :
    (cube d p s v x).seq (static d f (stack s v.box x)) =
      (((toll f v).tape.wl s).wr x).seq (cube d p' s v x) := by
  exact stackup (alongR (alongL (dock_toll ..))) (shuffle_p ..)

theorem cube_s (f : Tape M s s') (p v x) :
    (cube d p s v x).seq (dyn d p ((f.wr v.box).wr x)) =
      ((f.wr (load p v).box).wr x).seq (cube d p s' v x) := by
  exact stackup (alongR (dock_clear _ _ _ |>.right _ |>.symm)) (shuffle_s ..)

theorem cube_v {v v'} (f : Shoot M v v') (p s x) :
    (cube d p s v x).seq (dyn d p ((f.tape.wl s).wr x)) =
      (((haul p f).tape.wl s).wr x).seq (cube d p s v' x) := by
  exact stackup (alongR (alongL (dock_haul ..))) (shuffle_v ..)

theorem cube_x (f : Tape M x x') (p s v) :
    (cube d p s v x).seq (dyn d p (f.wl (s.mul v.box))) =
      (f.wl (s.mul (load p v).box)).seq (cube d p s v x') := by
  exact stackup ((dock_clear _ _ _).wl _ |>.left _) (shuffle_x ..)

/-- Cuff then banner. -/
theorem cube_fac (p s : Batch M.N) (g x) :
    cube d p s g x =
      (((uncuff g (M.value p)).band.wl s).wr x).seq (banner d p s g.box x) := by
  rw [cube, dock, banner, Tape.wl_seq, Tape.wr_seq, Tape.assoc]

/-- Equally, one can pull out the static value before releasing. -/
theorem banner_fac (p s v x : Batch M.N) :
    banner d p s v x = (shiftR (cargo p) s v x).band.seq (ship d p (stack s v x)) := by
  rw [banner, ship, Tape.wl_seq, Tape.wr_seq, shuffle, band_trans, band_trans, band_wr, band_wl,
    band_symm, Tape.assoc, ← Tape.assoc (((orient _ _ _).band.wl _).wr _), ← Tape.wr_seq,
    ← Tape.wl_seq, band_rewind, Tape.wl_id, Tape.wr_id, Tape.id_seq, ← Tape.assoc,
    ← shiftR_p, Tape.assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

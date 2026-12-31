module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Spin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.ApexPair

/-!
# Catching a wheel intersection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {t : Terrain} {D : Series t}

private def pitchBout {d : Desk t} {p : t.good} (q : d.Pitch p) (j : ℤ)
    {A : Zone t} (h : A p j) : Bout d A where
  p := q.ambient
  ctrl := q.focus
  tgt := q.lift.comp (d.read p j)
  hor x := by
    change q.lift (d.read p j _) = q.focus (d.sf _)
    rw [q.focus_sf,d.horizontal]
  z := ⟨⊤,⊥,isCompl_top_bot⟩
  central _ := Event.splits_yes le_top
  rule _ e := by
    dsimp only
    rw [inf_top_eq]
    exact q.switch (e _ _ h)

namespace Tune

variable {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)
  (p : ℕ → t.good) (j : ℤ)

lemma pitch_hit (w v) (u : R) (c : ∀ᶠ i in late, Q.c (p i) j = u)
    (x : a.hall.S)
    (n : a.hall.read p 0 x ⊓ a.hall.read p j (a.audience.atom w) ≠ ⊥)
    {z : a.hall.F} (f : a.scene.Horiz z.val) (le : a.crowd.atom (w+u • v) ≤ z) :
    a.hall.lift x ⊓ (a.K v).symm z ≠ ⊥ := by
  let q (i) := ((a.rich i).pitch (p i)).some
  let r (i) := (q i).focus
  let d (i) := (q i).lift.comp ((a.d i).read (p i) j)
  let l := a.zoom.beam (fun i => pb (q i).lift)
  have z0 (y) : a.ctrl r (a.scene.sf y) = l (a.scene.read p 0 y) := by
    obtain ⟨_,rfl⟩ := a.zoom.exists_rep y
    exact congrArg a.zoom.see (funext fun i => (q i).focus_sf _)
  have zj (y) : a.tgt d y = l (a.scene.read p j y) := by
    obtain ⟨_,rfl⟩ := a.zoom.exists_rep y; rfl
  have h : a.tgt d a.hall.strong = a.ctrl r a.hall.full := by
    rw [zj,← a.hall.lift_strong,z0,a.hall.gear,a.hall.gear]
  have shift : a.across v r (a.tgt d (a.audience.atom w).val) =
      a.tgt d (a.audience.atom (w+u • v)).val := by
    have g := a.across_tgt v r d h (fun _ => ⊤) w u (c.mono fun i e =>
      (a.tight i v).carry u w (pitchBout (q i) j e))
    rwa [Zoom.see_top,inf_top_eq,inf_top_eq] at g
  have target : a.tgt d (a.audience.atom (w+u • v)).val ≤ a.ctrl r z.val := by
    obtain ⟨s,e⟩ := f
    rw [← e,← a.scene.sf_hs,z0,← a.scene.read_hs p j,← zj]
    refine OrderHomClass.monotone _ (a.zoom.beam_le (fun i => pb (a.d i).sf) |>.mp ?_)
    change (a.crowd.atom (w+u • v)).val ≤ a.scene.sf (a.scene.hs s)
    rw [a.scene.sf_hs,e]
    exact le
  have back : a.tgt d (a.audience.atom w).val ≤ a.ctrl r ((a.K v).symm z).val := by
    change _ ≤ a.ctrl r ((a.bend v).symm z.val)
    rw [← (a.across v r).le_iff_le,shift,across_ctrl,OrderIso.apply_symm_apply]
    exact target
  intro dead
  apply n
  apply Subtype.ext
  change a.scene.read p 0 x.val ⊓ a.scene.read p j (a.audience.atom w).val = ⊥
  have inj : Function.Injective l := a.zoom.beam_inj _
  apply inj
  rw [InfHomClass.map_inf,map_bot,← z0,← zj]
  apply le_bot_iff.mp
  refine (inf_le_inf le_rfl back).trans ?_
  rw [← InfHomClass.map_inf]
  have low : a.scene.sf x.val ⊓ ((a.K v).symm z).val = ⊥ := congrArg Subtype.val dead
  rw [low,map_bot]

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

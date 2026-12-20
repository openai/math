module
public import OAI.NumberTheory.EllipticRank.Oscillator.Laminate
-- OAI.NumberTheory.EllipticRank changes: Masking proof at exact resolution.

public import OAI.NumberTheory.RankCircuits.Harp.Noise
public import OAI.NumberTheory.RankCircuits.Freeze.Fray

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

theorem Igneous.Rack.play_column {E : EC.Env} {r : Rack} {j : EC.Job E}
    {u v : r.Line j} (k : r.Actor j) (e : ∀ p, p.1 = k.1 → u p = v p) (i : r.Actor j) :
    Rack.play u i k = Rack.play v i k := by
  classical
  let := Fintype.ofFinite (r.Actor j)
  let w (t : r.Tile) : j.K := if t = k.1 then 1 else 0
  have eq : u * shade w = v * shade w := by
    funext p; by_cases h : p.1 = k.1
    · rw [Pi.mul_apply,Pi.mul_apply,e _ h]
    · simp [shade,w,h]
  have E := congrArg play eq
  rw [play_mul,play_mul,play_shade] at E
  have := congrArg (fun A : r.Stage j => A i k) E
  simpa [Matrix.mul_diagonal,w] using this

namespace Archive
open Harp
variable (z : Archive)

@[internal] def selected (p : IPred Tile) : ActiveMat z.E :=
  awaken z.E (z.k.panelMask ★(fun a => p a.1))

theorem price_selected (p : IPred Tile) : NF.price (z.selected p) = 0 :=
  le_antisymm (((awaken_clone z.E).price _).trans_eq (z.k.price_panelMask _))
    (NF.price_nonneg _)

variable [z.Ukulele]

private theorem packed_selected (p : IPred Tile) (m : MostTiles (fun b => b ∈ p)) :
    z.packed (z.selected p) = 1 := by
  have hs : z.main.Live hiSlot := by trop
  have pr : z.main.price (z.mainLift (z.selected p)) = 0 := by
    have h := z.mainLift_clone.price (z.selected p)
    rw [price_selected] at h
    exact (div_eq_zero_iff).mpr <| .inl (le_antisymm h (NF.price_nonneg _))
  have v : z.main.ver hiSlot (z.mainLift (z.selected p)) = 1 := by
    refine Eq.trans ?_ (z.main.ver_one hs)
    refine Freeze.fray (z:=z) hs
      ((z.main.cheapB_vert _).mpr (by trop)) ((z.main.cheapB_vert _).mpr (by trop))
      (m.mono ?_)
    intro b hb j eq σ i
    rw [← z.mainLift_clone.one,← (awaken_clone z.E).one]
    subst b
    standardize with hb
    classical
    simp only [Pas.bundle_apply,Pas.strand_apply]
    split; swap; · rfl
    split; swap; · rfl
    split; swap; · rfl
    simp only [Matrix.one_apply,Matrix.diagonal_apply]
    split
    next e => rw [e]; exact ite_eq_left hb
    next => rfl
  refine Eq.trans ?_ v
  apply HX.Hom.ext
  apply z.packed_eq_ver
  · rw [HX.Obs.top_q,HX.Obs.top_unit]; rtrop
  · rw [HX.Obs.top_q,price_selected]; trop

variable {u v : Line z.E}

theorem whirr_fray (a : Soft u) (b : Soft v)
    (e : MostTiles fun t => ∀ p, ifst p = t → u p = v p) :
    z.whirr u = z.whirr v := by
  obtain ⟨p,s,g⟩ := e
  have m : heightS.Mod (NF.price (z.selected p)) := by rw [price_selected]; trop
  rw [← mul_one (z.whirr u),← mul_one (z.whirr v),
    ← z.packed_selected p ⟨p,s,fun _ h => h⟩,whirr,whirr,
    ← z.packed_mul (z.cheap_play a) m,← z.packed_mul (z.cheap_play b) m,selected,
    ← (awaken_clone _).mul,← (awaken_clone _).mul]
  refine congrArg _ (congrArg _ ?_)
  standardize with g
  classical
  ext i j
  simp only [Matrix.mul_diagonal]
  split
  next h => rw [Rack.play_column _ (g _ h)]
  next => simp

theorem sound_fray (a : Vivid u) (b : Vivid v)
    (e : MostTiles fun t => ∀ p, ifst p = t → u p = v p) :
    z.sound u = z.sound v := by
  unfold sound driveActor driveAux
  apply congrArg
  apply HX.Obj.Iso.hom_injective
  rw [z.pilotZ_hom a.audition.awaken,z.pilotZ_hom b.audition.awaken]
  exact z.whirr_fray a.soft b.soft e

end Archive
end OAI.NumberTheory.RankCircuits

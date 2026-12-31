module

public import OAI.NumberTheory.Langlands.AG.Wing.Foot
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Nonzero

/-!
# A projective family over the centre

In a perfect blowup given by the Fire construction, the stamp line
can have nonzero Chern class even on a fibre.
-/

open CategoryTheory

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open AG Wing QC QIdeal Space perfection

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {X Z T M : Space k} {ι : Type} {u : Stem X ι} (F : Fire p u T)
  [StampAPI]

-- Make the lift for F on the nose (`liftS`, since centred); then use the
-- universal property, and regularity to identify stamp lines via the ideals.
private lemma family
    (lit : IsBlowup F.w.ideal F.π)
    {g : M ⟶ T} (solo : IsBlowup F.w.ideal g)
    {t : Stamp M} (ht : t.ideal = F.w.ideal.pull g)
    [IsPerfect p Z] (a : Coords Z (Option ι))
    {x : Z ⟶ T} (hx : ∀ i, (F.w.x i).pull x = 0) :
    ∃ q : Z ⟶ M, q ≫ g = x ∧ Nonempty ((t.pull q).L.sheaf ≅ a.L.sheaf) := by
  obtain ⟨j, hj⟩ := (solo.universal _ lit.domain.blowTest lit.principal lit.dense).exists
  have hr : F.stamp.Regular :=
    F.stamp.regular lit.domain.blowTest (by rw [F.ideal_stamp]; exact lit.dense)
  have hs : (t.pull j).ideal = F.stamp.ideal := by
    rw [F.ideal_stamp, Stamp.ideal_pull, ht, ← QIdeal.pull_comp, hj]
  have hd : ∀ i, Sec.map (0 : a.L.sheaf ⟶ unit Z) (a.v i) = (F.w.x i).pull x := by
    intro i
    rw [hx]
    rfl
  let h : Z ⟶ F.Y := homLift p (F.w.liftS x a 0 hd)
  refine ⟨h ≫ j, by rw [Category.assoc, hj]; exact F.w.liftS_s x a 0 hd, ?_⟩
  have hv : (F.v.pull h).Same a := F.w.liftS_v x a 0 hd
  exact ⟨((QC.pull h).mapIso (hr.iso hs)) ≪≫ hv.choose⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [CycleAPI k]
  [ChowModelAPI k] [ProjChowAPI k]

lemma blast [Finite ι] [Nonempty ι]
    (lit : IsBlowup F.w.ideal F.π)
    {g : M ⟶ T} (solo : IsBlowup F.w.ideal g)
    {t : Stamp M} (ht : t.ideal = F.w.ideal.pull g)
    {x : pt k ⟶ T} (hx : ∀ i, (F.w.x i).pull x = 0) :
    ∃ (S : Space k) (q : S ⟶ M), q ≫ g = S.toPt ≫ x ∧ c1 (t.pull q).L ≠ 0 := by
  let S := (ProjSpace (pt k) (Option ι)).perfection p
  let a : Coords S (Option ι) := (Coords.univ _ _).pull (proj p _)
  have h : ∀ i, (F.w.x i).pull (S.toPt ≫ x) = 0 := fun i =>
    congrArg (Sec.pull S.toPt) (hx i)
  obtain ⟨q, hq, ⟨e⟩⟩ := family F lit solo ht a h
  refine ⟨S, q, hq, ?_⟩
  rw [c1_iso e]
  exact nonzero p k (Option ι)

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

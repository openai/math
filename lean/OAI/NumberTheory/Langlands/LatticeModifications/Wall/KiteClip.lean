module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteReadyAPI.KiteReady
public import OAI.NumberTheory.Langlands.AG.Wing.Clipping
import OAI.NumberTheory.Langlands.MeadowIso

/-! # Calibrating the kite -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

open perfection AG.Wing

namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ)

/-- Measuring on the plain layer, with its ordinary model. -/
def yard : (Layer.plain S l).space ⟶ AffSpace (S.table l) Unit where
  app x := ((S.script l ≫ proj R.p _).app x.2, fun _ => core.proj R.p _ x.1)
  naturality φ x := Prod.ext ((S.script l ≫ proj R.p _).naturality φ x.2)
    (funext fun _ => congrArg (fun g => g.hom x.1) (core.map_proj R.p φ))

lemma yard_clip (n : ℕ+) :
    ((AffSpace.coord (S.table l) ()) ^ (n : ℕ)).pull (S.yard l) = S.clip l n :=
  Sec.ext fun A x => by rw [Sec.eval_pull, Sec.eval_pow]; exact (map_pow (core.proj R.p A).hom (show R.Coord A from x.1) _).symm

lemma yard_pe : PerfectEquiv R.p (S.yard l) := by
  intro A _
  have e := ((PerfectEquiv.of_isIso R.p (S.script l)).comp (.proj R.p _)) A
  have f := (CategoryTheory.ConcreteCategory.bijective_of_isIso (core.proj R.p A))
  refine ⟨fun _ _ h => Prod.ext (f.1 (congrFun (congrArg Prod.snd h) ())) (e.1 (congrArg Prod.fst h)), ?_⟩
  rintro ⟨x, u⟩
  obtain ⟨y, rfl⟩ := e.2 x
  obtain ⟨t, h⟩ := f.2 (u ())
  exact ⟨(t, y), Prod.ext rfl (funext fun | () => h)⟩

lemma yard_flam :
    S.flam l ≫ S.yard l = proj R.p _ ≫ stub _ := by
  apply (cancel_epi (S.script l)).mp
  rw [flam, Category.assoc, IsIso.hom_inv_id_assoc]
  exact Space.hom_ext fun A _ => Prod.ext rfl (funext fun _ => map_zero (core.proj R.p A).hom)

end Shape

lemma kiteReadyAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartedAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k]
    [FlatCyclesAPI R.k] [ChowModelAPI R.k] [QPFlatAPI R.k]
    [AmpleAPI] :
    KiteReadyAPI R := by
  constructor
  intro W T ι l n K h
  have ha : PerfectQP (W.atlas l) :=
    PerfectQP.of_iso (asIso (W.script l)) (h.clean.plain.body.qp.perfection R.p)
  let e : R.line ≅ R.meadow Unit := {
    hom := ⟨fun x _ => x, fun _ _ => rfl⟩
    inv := ⟨fun f => f (), fun _ _ => rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }
  have hl : PerfectQP R.line :=
    PerfectQP.of_iso (e ≪≫ asIso (R.meadowPerf Unit))
      (((Body.point R.k).aff Unit).qp.perfection R.p)
  have ht := hl.prod ha
  have pf := W.flam_foot l K.F n h.clip h.flam (ht.charted.isPerfect R.p)
  obtain ⟨ir, z, full, cut⟩ := calibrated h.clean.plain ht (W.yard_pe l) _ (W.yard_flam l)

  refine ⟨ir, z, ⟨pf, h.clean, ht, full, by positivity, ?_⟩, ?_⟩
  · rw [h.clip, h.flam, ← W.yard_clip]
    exact cut _ n.pos
  · rw [h.flam, ← W.yard_clip]
    have e := cut 1 Nat.one_pos
    rw [Nat.cast_one, one_smul] at e
    exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

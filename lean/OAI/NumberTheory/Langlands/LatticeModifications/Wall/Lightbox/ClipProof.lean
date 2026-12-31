module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Sensor
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Slicing and inserting the packed class
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open Shape.Center Classical

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {c : S.Center}

lemma sash_hp [ChernAPI R.k] (u : c.profile.Aux) :
    A.pull (sashMap c u) (hyperplane (QC.free _ _)) = c.panels ⟨c.i,.inr u⟩ := by
  let d := c.profile.dim u + 1
  let e := clipBasis (R := R) d
  have h : A.pull (Grass.congr 1 e).inv (hyperplane (QC.free _ _)) =
      c1 (ProjB.O1 (QC.column _ _)) := by
    change A.pull _ (c1 (ProjB.O1 _)) = _
    rw [← c1_pull]
    exact c1_iso (Grass.preIso _ (.of_isIso e.hom))
  erw [sashMap, panels, ← c.idx_apply, Equiv.symm_apply_apply, Profile.castLine, Profile.sashLine,
    A.pull_comp, A.pull_comp, A.pull_comp, h, c1_pull, c1_pull, A.pull_comp]

lemma marker_power [TileOrientation R.p R.k R.n R.E] [ChernAPI R.k]
    {z : c.Quill} (s : c.Shoot (c.pleat z)) [s.X.IsPerfect R.p] (e) :
    A.pull (clipMarker s) (S.trimPower c.i e) = A.pull s.toCenter (c.curl z e) := by
  rw [curl, Shape.trimPower, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  have v :
      clipMarker s ≫ pi.π _ ⟨c.i,u⟩ =
        perfection.homLift R.p (s.toCenter ≫ (c.trim z).ι ≫ sashMap c u) :=
    pi.lift_π ..
  rw [map_pow, map_pow, map_pow, Shape.auxHp, ← A.pull_comp, ← Category.assoc, v,
    perfection.homLift_proj, A.pull_comp, A.pull_comp, sash_hp]

variable [FlatBasic R.k]

lemma sap_cap {X Y : Space R.k} {f : X ⟶ Y}
    (α : Op f) (a : A X) (hf : BRep f) (b : Branch f) :
    (Op.capOut a _ α).sap = α.sap * a := by
  rw [mul_comm]
  exact α.thenAs_pick a (Category.id_comp f) hf b.diagonal (.id _)
    (Category.id_comp f) (Category.id_comp f) (Category.id_comp _)

variable [TileOrientation R.p R.k R.n R.E] [Good (pt R.k)]
  [MarkerOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E]

omit [FlatBasic R.k] [TileOrientation R.p R.k R.n R.E] [Good (pt R.k)] in
lemma single_interpret (L : SlotLevel c.profile.word) (x : S.Scroll c.i L.a) (e : Ray S c.i) :
    interpret L (Pi.single e x) = Op.capOut (A.pull prod.snd (S.trimPower c.i e.exp)) _
      ((bounded.pd L.t L.l x).base (prod.map_fst_pb _ _)) := by
  rw [interpret, LinearMap.sum_apply, Finset.sum_eq_single e]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    rfl
  · intro j _ hj
    simp [hj]
  · simp

variable [MarkProper R.p R.k R.n R.E]
  [MarkerAPI R.p R.k R.n R.E] [MarkerProper R.p R.k R.n R.E]
  [ProperCancel (Space R.k)] [TrimOrientLaws R] [Sensor R]

lemma clipped {Y : Space R.k} {g : Y ⟶ c.carpet} (s : c.Shoot g) (q : s.X ⟶ S.auxiliary)
    {power : Ray S c.i → A Y} {coeff : Ray S c.i → Op s.X.toPt}
    (h : ∀ e : Ray S c.i, A.pull q (S.trimPower c.i e.exp) = A.pull s.toCenter (power e))
    (k : BRep s.X.toPt → ∀ e, coeff e = Op.capOut (A.pull q e.mirror) _ s.orient) :
    Clipped s q power coeff where
  power_eq := h
  entry {a} b hb := by
    have pr : BProper (prod.lift b q) :=
      .of_comp hb (((TrimOrientLaws.aux S).base (prod.isPullback _ _).flip).rep)
    let := c.unique
    rw [funext (k (hb.comp bounded.proper).rep)]
    exact ⟨pr, Sensor.assembles b q pr _⟩
  slice L {ζ} u x e := by
    intro sq j
    let f := uBranch.pieceProject R.p R.k R.σ c.profile.word L.a L.t L.l
    let t := prod.map_fst_pb f S.auxiliary
    have r : BRep f := (MarkerProper.project L.range (bounded.ι_mapsBounded ..) bounded.proper).rep
    have b : Branch f := MarkerAPI.piece_branch L.range
    obtain ⟨op, eq⟩ := (interpret L (Pi.single e x)).pull_sap
      (r.base t) (b.base t).diagonal sq j (sq.lift_snd ..)
    refine ⟨r.base t, op, ?_⟩
    have eq' : j ≫ pb.fst .. = prod.lift u.sheet q := sq.lift_fst ..
    rw [← eq, eq', single_interpret, sap_cap _ _ (r.base t) (b.base t),
      Op.base_sap _ r b.diagonal, map_mul, ← A.pull_comp, ← A.pull_comp,
      show prod.lift u.sheet q ≫ prod.snd = q from rfl, h]
    rfl

public theorem clip [ChernAPI R.k] (c : S.Center) : Clip c where
  marker s _ := clipped _ _ (fun _ => marker_power ..) (by
    intro _ e
    rw [Ray.mirror, marker_power]; rfl)
  bare {inst} s := by
    let := c.bare
    have one (e) : S.trimPower c.i e = 1 := Fintype.prod_empty _
    apply clipped
    · intro _
      rw [one, map_one, map_one]
    · intro r e
      rw [Ray.mirror, one, map_one]
      exact (Op.thenAs_unit _ r).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

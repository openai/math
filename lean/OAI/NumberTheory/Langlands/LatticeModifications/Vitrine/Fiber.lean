module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Motif
public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Blast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Burner
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Cutwater
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Center

/-!
# A nonconstant fibre detected by the stamp

For the discrepancy example (P4 Intro L199–203).
-/

open CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open AG Space Wall Shape Rattle

section

variable {R : Roster}

private def origin (S : Shape R) (l : ℕ) : pt R.k ⟶ (Layer.plain S l).sp where
  app {A} _ := ⟨((0 : R.Coord A), (1 : S.Matrices (R.Jet l A))), rfl⟩
  naturality f _ := Subtype.ext <| Prod.ext
    (map_zero (core.map R.p f).hom).symm
    (map_one (Matrices.map (R.jetMap l f))).symm

private abbrev center (S : Shape R) (l : ℕ) :=
  origin S l ≫ (Layer.plain S l).spIncl

variable {S : Shape R} {r : S.Rattle} (z : r.Hot)

private lemma center_forget {l : ℕ} (hl : 1 ≤ l) :
    center S l ≫ ((Layer.plain S l).forgetPlain hl).map = center S 1 := by
  ext A a : 2
  exact Prod.ext rfl (map_one (Matrices.map (JetRing.lower (ENat.natCast_le_natCast.mpr hl))))

/-- The fibre over the origin at level 1 is still seen at higher level. -/
private lemma on_special {T : Trait S} (M : Model (Layer.plain S 1) T)
    {l : ℕ} (hl : 1 ≤ l) {Z : Space R.k} {q : Z ⟶ M.space}
    (hq : q ≫ M.map = Z.toPt ≫ center S 1) :
    ∃ f : Z ⟶ (M.spool hl).special.space,
      (∃ pt, f ≫ (M.spool hl).special.base = Z.toPt ≫ pt) ∧
      f ≫ (M.spool hl).spIncl ≫ (M.spoolMap hl).map = q := by
  have h : q ≫ M.map = (Z.toPt ≫ center S l) ≫ ((Layer.plain S l).forgetPlain hl).map := by
    rw [Category.assoc, center_forget, hq]
  let g : Z ⟶ (M.spool hl).space := pb.lift _ _ h
  have hg : g ≫ (M.spool hl).map = (Z.toPt ≫ origin S l) ≫ (Layer.plain S l).spIncl := rfl
  let f : Z ⟶ (M.spool hl).special.space := pb.lift _ _ hg
  exact ⟨f, ⟨origin S l ≫ (Layer.plain S l).spBase, rfl⟩, rfl⟩

variable (xd : z.a.x.down = true) (yd : z.a.y.down = false)
  (xy : z.a.y.factor = z.a.x.factor)
  (xr : z.a.x.rank < R.n)

include xd yd xr in
private lemma strand_nonempty : Nonempty z.Strand := by
  refine ⟨⟨⟨_, xr⟩, ?_⟩⟩
  simp [yd, Step.blockPred, Step.High, xd]

include xd yd xy

-- At the origin all the probe entries are off-diagonal zeros.
private lemma center_zero {l : ℕ} (hl : 0 < (l : ℕ∞)) (d : ℕ+) (i) :
    ((z.wheel hl d).x i).pull (center S l) = 0 := by
  ext A a : 2
  cases i with
  | none =>
    change (core.proj R.p A).hom ((0 : R.Coord A) ^ d.val) = 0
    rw [zero_pow d.pos.ne', map_zero]
  | some i =>
    have hi : i.val ≠ z.a.y.zeroIdx := by
      intro h
      have hi' := i.property
      rw [h, yd] at hi'
      simp [Step.blockPred, Step.High, xd, xy, Step.zeroIdx, z.a.x.rank_pos] at hi'
    let u : S.atlas l A := (1 : S.Matrices (R.Jet l A))
    have hu : (S.page l).app u = (1 : S.Matrices (JetRing R.p l A)) :=
      map_one (Matrices.map (JetRing.map (core.proj R.p A).hom.toRingHom))
    change Exchange.probe z.a.y (z.g hl ((S.page l).app u)) i.val = (0 : A)
    have hg : z.g hl ((S.page l).app u) = 1 := by
      rw [hu]
      exact map_one (Gauge.map (JetRing.residue hl))
    simp [Exchange.probe, hg, yd, hi]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k] [CycleAPI R.k]
  [ChowModelAPI R.k] [ProjChowAPI R.k] [StampAPI] [KiteAPI R]

include xr in
private lemma detect (solo : r.Solo z.i z.a)
    {A : Ordnance S} {o : r.Spark A} {b : Fuel o} (hb : b.Sound)
    {l : ℕ} (hl : 1 ≤ l) :
    ∃ (T : Space R.k) (f : T ⟶ (b.M.spool hl).special.space),
      (∃ pt, f ≫ (b.M.spool hl).special.base = T.toPt ≫ pt) ∧
      c1 ((b.coal z).u.stamp.pull
        (f ≫ (b.M.spool hl).spIncl ≫ (b.M.spoolMap hl).map)).L ≠ 0 := by
  have := strand_nonempty z xd yd xr
  obtain ⟨c⟩ := KiteAPI.cargo (z.kite_strong (l := 1) (by decide) hb.valid
    Exchange.invariant (Layer.water_affine S))
  have h := (hb.solo z solo).1
  have hi : (b.coal z).u.stamp.ideal = _ := hb.ideal z
  rw [z.hub_eq hb.valid] at h hi
  obtain ⟨T, q, hq, ne⟩ := blast _ c.blowup h hi (center_zero z xd yd xy _ _)
  obtain ⟨f, hf, hg⟩ := on_special b.M hl hq
  exact ⟨T, f, hf, by rw [hg]; exact ne⟩

end

public theorem fiber_of (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)
    [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [CycleAPI k]
    [ChowModelAPI k] [ProjChowAPI k] [StampAPI] [KiteAPI (pew (ground p k hp))] :
    Fiber p k hp := by
  intro A o b l hl
  exact detect (chord p k hp).z rfl rfl rfl (show 1 < 2 by decide)
    ⟨rfl, fun _ h => (h rfl).elim⟩ b.sound hl

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

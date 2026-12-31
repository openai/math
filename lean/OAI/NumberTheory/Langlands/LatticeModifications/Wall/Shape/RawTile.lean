module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Tiling the raw special fibre -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG Space Filter
variable {R : Roster} (S : Shape R)

lemma raw_tile_of_plain [CrownAPI S]
    (h : ∀ l, (Layer.plain S l).Valid) :
    ∀ᶠ l : ℕ in atTop, (S.gd l).Tiled := by
  filter_upwards [CrownAPI.eventually_gilded (S := S)] with l hl
  let O := Layer.plain S l
  let s : S.atlas O.level ⟶ O.sp := {
    app := fun x => ⟨((0 : R.Coord _), x), rfl⟩
    naturality := fun f _ => Subtype.ext
      (Prod.ext (map_zero (core.map R.p f).hom).symm rfl) }
  have e : (S.atlasAct O.level).Equivariant O.spAct s :=
    Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)
  have : IsIso s := ⟨O.spBase, rfl, hom_ext fun _ x => Subtype.ext (Prod.ext x.property.symm rfl)⟩
  exact (hl (h l) le_rfl).tiled.closed e.map e.actor_cart (ClosedImm.of_isIso s)

variable [CourtyardAPI R.k] [ChartedAPI R.k]

lemma plain_via_court (l : ℕ) : (Layer.plain S l).Valid where
  charted := by
    have p : PerfectQP R.line := PerfectQP.of_iso
      (R.lineMeadow ≪≫ asIso (R.meadowPerf Unit))
      ((CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).1.perfection _)
    exact p.charted.prod (S.atlas_pqp l).charted
  etale _ _ hu := hu.etale
  iso := IsoAbove.of_isIso (𝟙 _) _

lemma eventually_raw_tile [CrownAPI S] :
    ∀ᶠ l : ℕ in atTop, (S.gd l).Tiled :=
  S.raw_tile_of_plain S.plain_via_court

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Store.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Frond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UnaryAperture
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RawTile
import OAI.NumberTheory.Langlands.AG.GD.Tiled.TileMinimal

/-!
# Air at high levels and the reservoir model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open _root_.CategoryTheory

lemma reusable [Crewed.RecastAPI S] : Store.Reusable S := by
  intro s r h A hi p
  obtain ⟨M,n,loose,⟨f⟩⟩ := h.nice.recast h.loose A.T A.N
  let X : A.Rig := ⟨_,p,M,n,loose,hi⟩
  have hp : (1 : ℕ∞) ≤ s.l := by exact_mod_cast h.positive
  refine ⟨X,f.fee s.e,f.carries hp h.price,⟨⟨le_rfl,f.iso.hom,?_,fun _ _ _ _ => f.eval ..⟩⟩⟩
  have e : X.O.forgetPlain le_rfl = Layer.Map.refl X.O :=
    Layer.Map.eq_plain rfl
  erw [e]
  exact f.over.trans (Category.comp_id _).symm

lemma breathing [CrownAPI S] [LandAPI S] [ChartedAPI R.k] [GD.TileAPI R.k] :
    Breathing S := by
  filter_upwards [CrownAPI.eventually_gilded (S := S)]
  rintro _ h A _ X rfl d y
  obtain ⟨r,pos,p⟩ := y.aperture X.nice.toValid (h X.nice.layer le_rfl) S.valid_principal
  exact ⟨r,pos,GD.positive_weak p⟩

lemma bare [CourtyardAPI R.k] [CrownAPI S] [S.BedAPI] [ChartedAPI R.k] [GD.TileAPI R.k] :
    Bare S := by
  filter_upwards [eventually_ge_atTop 1,S.eventually_raw_tile]
  intro l hl t
  have : NeZero l := ⟨Nat.ne_zero_of_lt hl⟩
  have b := S.bed l
  exact fun _ m => t.weakAt_minimal (GD.tileBase b.charted (b.fresh.arr b.charted).1) m

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Recognition
public import OAI.NumberTheory.Langlands.LatticeModifications.Drape.Drape
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TwillLit

/-!
# Frill laws
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) [Finite E]

variable [Grass.API] [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]
  [Drape p k n E]

lemma eye_lit (σ : E ≃ E) (l : ℕ∞) (hl : 0 < l) :
    a.WellLit p k (a.iris p k σ l) := by
  obtain ⟨Y,g,hg,-,h⟩ := Drape.free hl (a.lid p k σ l)
  have pale : a.IsPale p k (g ≫ a.iris p k σ l) := by
    intro e
    rw [BK.pull_cl, Category.assoc, ← a.tileChain_src p k,
      ← Category.assoc (a.iris ..), (a.eye_pb ..).w, Category.assoc]
    exact plain_of_free k (h e).some
  intro j
  apply hg
  rw [← A.pull_comp, a.pale_lit p k _ pale j]
  have t := a.map_c (a.tint p k (a.iris p k σ l)) (A.pull g).toRingHom j
  have e : (A.pull g).toRingHom ∘ a.tint p k (a.iris p k σ l) =
      a.tint p k (g ≫ a.iris p k σ l) := funext (fun _ => a.pull_tint p k ..)
  rw [e] at t
  exact t.symm

variable [TileOrientation p k n E] [TileOrientationLaws p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [ThreadLaws p k n E] [FlatBasic k] [GrassChowAPI k] [LoomEulerLaw k n E]
  [WeftSelfPair p k n E] [MossLaw p k n E] [IsAlgClosed k] [OpDetectAPI k]

variable (n E) in
theorem loomFrillLaw : LoomFrillLaw p k n E where
  eye_lit a σ l hl := a.eye_lit p k σ l (by exact_mod_cast hl)
  fixed_lit a _ f _ h := a.pale_lit p k f (a.fixed_pale p k f h)
  weft_recognize a := a.weft_recognize p k

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Pollen
import OAI.NumberTheory.Langlands.AG.GD.FrameScene.Troupe

/-!
# Descending a wire's signature

Coated lattice and its priced-powers data. The signature on canopy
points is already determined downstairs by `arrow`. We package the
upstairs and downstairs signatures, proving compatibility, stability
and the field test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory Hasse
open scoped TensorProduct
open canopy Cable

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
  {n : ℕ} {E : Type} {e : E}

namespace Sap

variable (s : Sap F n E)

structure Scent (L : (s.z.socket.system e).Lat) where
  coat : Socket.Coat (down f) L
  nectar : Nectar (s.action e) L s.b

lemma scent [Pollen R] [PerfectLocal R.p (canopy f)] [PerfectLocal R.p (canopyGd F).arr]
    {L : (s.z.socket.system e).Lat} (h : Socket.Coat (down f) L) :
    Nonempty (s.Scent L) := (Pollen.nectar (s.margin h) s.large).map fun q => ⟨h,q⟩

include s in
lemma tall : 0 < (l:ℕ∞) := zero_lt_one.trans_le s.lvl

namespace Scent
variable {s} {L : (s.z.socket.system e).Lat} (q : s.Scent L)

def sig (x : X.Pt) := q.nectar.sig (ptMap (up f s.tall) x)

lemma down_eq (z) : q.sig (ptMap (down f) z) = q.nectar.sig z := by
  refine coarse s.tall _ ?_ z
  intro K _ _ _ x y eq
  let := charP_of_injective_algebraMap (algebraMap R.k K).injective R.p
  exact q.nectar.transport x y (s.arrow q.coat x y eq)

lemma stable (U : Set (Sig s.b n)) : G.Stable (q.sig ⁻¹' U) := by
  refine stable_down F s.tall fun t => ?_
  simp only [Set.mem_preimage,q.down_eq,q.nectar.stable]

lemma closed (σ : Sig s.b n) : IsClosed {x | q.sig x ≤ σ} :=
  (q.nectar.closed σ).preimage (continuous_ptMap _)

lemma reads {A : R.Alg} [PerfectRing A R.p] (x : canopy f A) (σ) :
    ((s.action e).pair L x).HasSig σ ↔
    ∀ p, q.sig (point ((down f).app x) p) = σ := by
  simp only [q.nectar.reads,← ptMap_point,q.down_eq]

lemma field {K : Type} [Field K] [Algebra R.k K] [ZeroCast K R.p] [PerfectRing K R.p]
    (x : canopy f (CommAlgCat.of R.k K)) (σ) :
    ((s.action e).pair L x).HasSig σ ↔ q.sig (point ((down f).app x) ⊥) = σ := by
  rw [← ptMap_point,q.down_eq]
  exact q.nectar.field ..

end Scent

variable {s}

lemma Scent.pull_std (q : s.Scent (s.std e))
    {Y : Space R.k} {H : GD Y} {g : Y ⟶ X} (J : H.Map G g)
    (r : (s.pull J).Scent ((s.pull J).std e)) (y) :
    q.sig (ptMap g y) = r.sig y := by
  obtain ⟨K,_,_,_,z,rfl⟩ := GD.FrameScene.geometric y
  let := charP_of_injective_algebraMap (algebraMap R.k K).injective R.p
  let w := (up (g ≫ f) s.tall).app z
  rw [ptMap_point]
  exact (q.field ((changeBase f g).app w) _).mp ((r.field w _).mpr rfl)

end Sap
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

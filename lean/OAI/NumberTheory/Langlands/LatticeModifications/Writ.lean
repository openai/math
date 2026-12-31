module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.AG.Chern

/-!
# Decorator polynomial for a Marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] {ι : Type}
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}

namespace Rialto

lemma MassAPI.cast_nil [MassAPI k] [ChernAPI k] (P : Profile n E)
    (a : Mosaic P.word) (i : P.Aux) :
    c1 (P.castLine a k (.inr i)) ^ (P.dim i + 1) = 0 := by
  let M := warpBundle k (P.dim i + 1)
  have h : Palace (ProjB M) (0 + P.dim i) (picSpan fun _ : Unit => ProjB.O1 M) := by
    refine .step _ (rank_warpBundle ..) (.start _) 0 ?_
    rw [map_zero, add_zero]
    exact PicGenerated.line ()
  rw [Profile.castLine, Profile.sashLine, c1_pull, c1_pull, ← map_pow, ← map_pow,
    (MassAPI.panorama h).outside ((c1_degree _).pow (P.dim i+1)) (by rw [Set.mem_Icc]; omega),
    map_zero, map_zero]

end Rialto
namespace Profile.Marker

def high (_z : P.Marker a k) (idx : P.Panel ≃ ι) (j : ι) : A (P.castSpace a k) :=
  c1 (P.castLine a k (idx.symm j))
/-- Monic (negative leading convention), homogeneous, constant term
the center graph; vanishes under substitution to blowup. -/
structure Writ (z : P.Marker a k) (idx : P.Panel ≃ ι) (B : Regalia ι) : Prop where
  homog : B.Homog z.gap
  monic : B.Monic z.gap
  graph :
    (flatOp (toPt (P.castSpace a k))).thenAs (B.normal (z.high idx) 0) (Category.id_comp _) =
    (flatOp (toPt z.C)).post z.ι rfl
  blow {Q : QC (P.castSpace a k)} (m : Q ⟶ QC.unit _) (cuts : Bev.Cuts z.ι m) :
    B.normal (A.pull (Grass.π Q 1) ∘ z.high idx) (-hyperplane Q) = 0

end Profile.Marker

variable (k) in
class Rialto.WritAPI : Prop where
  exists_writ {ι : Type} {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
    (z : P.Marker a k) (idx : P.Panel ≃ ι) : ∃ B, z.Writ idx B

lemma Profile.Marker.has_writ [Rialto.WritAPI k] (z : P.Marker a k) (idx : P.Panel ≃ ι) :
    ∃ B, z.Writ idx B :=
  Rialto.WritAPI.exists_writ z idx

end OAI.NumberTheory.Langlands.LatticeModifications

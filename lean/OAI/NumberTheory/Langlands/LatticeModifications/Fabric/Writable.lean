module

public import OAI.NumberTheory.Langlands.WireSys.FromFlat
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.Pull

/-!
# A universal splitability criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac


variable {K N : Ac.{0}} [Tensor K] [Tensor N]

/--
If the cut is charted by the same arrow at every specialization
(flat on image), we can split it in N. Also dual.

In our application N (ink) consists of arrows which specialize everywhere
in a family. Family members are flat on image. A uniformly charted cut will
admit a splitting which specializes everywhere, thus belongs to the ink.
-/
structure Writable (H : TFun K N) (T : WireSys N) : Prop where
  row {X Y : K} (f : Mor X Y) (p : (T.pull H).pred X) :
    (∀ {S} (e : (T.pull H).Spec S), (∀ {Z} (q : (T.pull H).pred Z), S.FromFlat (e.sp q)) →
      S.map f (e.sp p) = ⊤ ∧ S.mass Y = rk (e.sp p)) →
    ∃ u, u ≫ₐ H.map f = aid _ ∧ T.map u ⊤ = p
  col {X Y : K} (f : Mor Y X) (p : (T.pull H).pred X) :
    (∀ {S} (e : (T.pull H).Spec S), (∀ {Z} (q : (T.pull H).pred Z), S.FromFlat (e.sp q)) →
      S.pre f (e.sp p) = ⊥ ∧ S.mass Y = S.mass X - rk (e.sp p)) →
    ∃ u, H.map f ≫ₐ u = aid _ ∧ T.pre u ⊥ = p

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric

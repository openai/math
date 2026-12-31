module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Enamel
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# The solution cut is a cylinder
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}

variable {r : Book K Badges} [FurnaceKit]

theorem padded_d (m : Mill K Badge) (r : Book K Badges) (H : TFun K N) (c : Cell Badge) :
    H.map (m.cell c).d ▷ₐ H (r.v c.G) ≫ₐ (m.padRowIso r H c).hom =
      (m.padColIso r H c).hom ≫ₐ H.map ((m.pad r).cell c).d := by
  dsimp only [Mill.padColIso, Mill.padRowIso, IsoA.trans, AF.iso]
  rw [raₐ% H.mul_nat_right, Mor.seq_assoc, ← H.map_seq,
    (FurnaceKit.law.pad m r).d, H.map_seq]

theorem solution_cyl (T : WireSys N) (g : Chart (m.pad r) H)
    (hs : (g.row c).Split) :
    ∃ p, (T.pull H).map (m.padCol r c).hom ((T.pull H).ten.cyl (r.v c.G) p) =
      solution T (g.col c) (g.test c) := by
  let g₀ : Chart m H := ⟨g.base, fun _ => .full _⟩
  let p := kernelSolution T (g₀.col c) (H.map (m.cell c).d) (g₀.row c)
  refine ⟨p, ?_⟩
  let law := FurnaceKit.law.pad m r
  have h := kernelSolution_pad T _ _ (law.col g₀ g rfl c) (law.row g₀ g rfl c)
    (padded_d m r H c)
  refine Eq.trans ?_ (h.trans (kernelSolution_eq T _ _ hs))
  change _ = T.map (_ ≫ₐ H.map _) (T.ten.cyl (H (r.v c.G)) p)
  rw [T.map_seq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric

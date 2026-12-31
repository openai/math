module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.PortTM

/-!
# The category of specializing arrows of a relay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C : Ac.{0}} [Tensor K] [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {F : TFun K C} {A : Armor} {G : TFun K A.B.N} {X Y Z : K}

namespace Relay

variable (r : Relay F A G)

def Match (f : Mor (F X) (F Y)) (p : Mor (G X) (G Y)) : Prop :=
  ∀ v, (r.obs v).Rel f ((A.eye v).eval.map p)

theorem map (f : Mor X Y) : r.Match (F.map f) (G.map f) :=
  fun v => (r.obs v).rel_map f

variable {r} {f : Mor (F X) (F Y)} {p : Mor (G X) (G Y)}

theorem Match.seq {g : Mor (F Y) (F Z)} {q : Mor (G Y) (G Z)}
    (h : r.Match f p) (i : r.Match g q) : r.Match (f ≫ₐ g) (p ≫ₐ q) := by
  intro v
  rw [AF.map_seq]
  exact (h v).seq (i v)

theorem Match.wr (h : r.Match f p) (Z : K) :
    r.Match (F.tm f (aid (F Z))) (G.tm p (aid (G Z))) := by
  intro v
  rw [tm_left, tm_wr G (A.port v)]
  exact (h v).wr ((r.obs v).wr_of_cyl _ _ (fun Y s => (r.view v).sp_cyl Y s)) Z

def lock (r : Relay F A G) : Latch F G where
  rel := r.Match
  unique h i := A.joint fun v => (h v).unique (i v)
  map := r.map
  seq := Match.seq
  add h i v := by rw [AF.map_add]; exact (h v).add (i v)
  neg h v := by rw [AF.map_neg]; exact (h v).neg
  tm h i := by
    rw [tm_decomp F, tm_decomp G]
    exact (h.wr _).seq ((r.map _).seq ((i.wr _).seq (r.map _)))

theorem allows (r : Relay F A G)
    (h : ∀ v, ∃ g, (r.obs v).Rel f g) : r.lock.allows f := by
  choose g hg using h
  obtain ⟨p,e⟩ := r.graph (F.toAF.graphSb f) g hg
  exact ⟨p, fun v => by rw [e v]; exact hg v⟩

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric

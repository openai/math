module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Valuable plates -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
open _root_.CategoryTheory DG

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T]
  {M : Machine I} {a : Abacus M D T} {B : Playbill M D ι}

theorem live_iff (a : Abacus M D T) (B : Playbill M D ι) (x t) :
    (a.roll B).live x t ↔ B.edict.head.Live (B.grove.sheet x * a.ruler.sheet t).tag := by
  unfold roll plate start
  rw [← tagLoad a.stamp]

variable (s : B.Setup) (rul : a.ruler.Accepts B.edict)
include s rul

theorem pair (x t) :
    LoadPair M B.edict.st (B.grove.sheet x) (a.ruler.sheet t) := by
  have q : B.edict.loom.OK _ := rul t
  exact ⟨(s.parcel x).free, q.free, (s.use x (a.ruler.packet _ rul t)).1⟩

variable {G : Graph} {f : G.Map B.seeds}

theorem placed_reset (f : G.Map B.seeds) : (a.reset B).Placed B 1 f :=
  ⟨one_pos, s.stamp.1.scaled,
    fun t => (s.stamp.2 _ (rul t).allowed (rul t).usage.spare),
    fun x => (s.context (f.obj x)).3⟩

namespace Placed

variable {r : ℝ} (p : a.Placed B r f)
include p

theorem marked (x t) : Marked B.edict.st a.stamp.mark (a.plate B (f.obj x) t) :=
  (pair s rul _ t).marked p.scaled (p.seed x) (p.packet t)

theorem lit {x t} (h : (a.roll B).live (f.obj x) t) :
    Lit B.edict.st B.edict.head (a.plate B (f.obj x) t) :=
  ⟨⟨_,p.marked s rul x t⟩,h⟩

theorem valuable (pad : 0 ≤ B.edict.st.pad) (head : B.edict.head.Valid B.edict.st.F)
    {x t} (h : (a.roll B).live (f.obj x) t) :
    Valuable B.edict.st B.edict.head (a.plate B (f.obj x) t) :=
  (p.lit s rul h).valuable pad head

end Placed
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus



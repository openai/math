module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit.Air
public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-! Knitting row beams. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Filter
open scoped Topology ENNReal
namespace Knit

variable [Serre.Available.{0}] {I K : Type} {J : I → Type}
    {U : UFrame I} {g : ∀ i, Fog (J i)} {V : UFrame K} (w : Knit U g V)

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    (F : ∀ i, AF (C i) (g i).world)

structure Emits : Prop where
  exact : ∀ i, (F i).Exact
  price : ∀ i X, w.price i (F i X) = ENNReal.ofReal (len (C i) X)

def onSeq : AF (U.ranked C).Seq w.flat.world :=
  (U.ranked C).full.incl.seq ((AF.piMap F).seq w.air.af)

namespace Emits
variable {w F} (e : w.Emits F)
include e

lemma seq_exact : (w.onSeq F).Exact := by
  intro _ _ _ _ _ h
  exact w.air.exact (AF.piMap_exact e.exact ((U.ranked C).full.incl_exact h))

lemma air_ν (y : ∀ i, C i) :
    w.flat.ν (w.air.obj (fun i => F i (y i))) = (U.ranked C).mass y :=
  tendsto_nhds_unique (w.tendsto _) (((U.ranked C).tendsto_mass y).congr
    fun _ => (e.price _ _).symm)

lemma inverts : (w.onSeq F).Inverts (U.ranked C).negligible.Weak :=
  Serre.inverts e.seq_exact fun X h =>
    (w.flat.ν_eq_zero _).mp ((e.air_ν ((U.ranked C).full.incl X)).trans
      ((U.ranked C).vanishes _ h))

/-- Knitting through ranked sequences when the row beams have costs matching length. -/
def shine : AF (U.ranked C).cat w.flat.world :=
  (U.ranked C).desc _ e.inverts

lemma shine_exact : e.shine.Exact :=
  (U.ranked C).desc_exact _ _ e.seq_exact

variable (X Y : (U.ranked C).cat)

lemma shine_obj : e.shine X = w.air.obj (fun i => F i (X.rep i)) := rfl

lemma shine_ν : w.flat.ν (e.shine X) = ENNReal.ofReal (len _ X) := by
  rw [ULPlan.ofReal_len, ULPlan.elen_eq, shine_obj, e.air_ν]

lemma shine_map (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    e.shine.map ((U.ranked C).map X Y f) = w.air.map (fun i => (F i).map (f i)) :=
  (U.ranked C).desc_map _ e.inverts X Y f

lemma shine_sub (s : ∀ i, Sb (X.rep i)) :
    e.shine.sub ((U.ranked C).sub X s) = w.air.cut (fun i => (F i).sub (s i)) := by
  let Z := (U.ranked C).obj (fun i => (s i).obj)
    ((U.ranked C).ok_monic (fun i => (s i).incl) (fun i => (s i).incl_monic)
      ((U.ranked C).ok_rep X))
  let f : ∀ i, Mor (Z.rep i) (X.rep i) := fun i => (s i).incl
  have c : s = fun i => (f i).range := funext fun i => (s i).range_incl.symm
  rw [c, ULPlan.sub_range, e.shine_exact.sub_range]
  simp_rw [fun i => (e.exact i).sub_range, Fuse.cut_range]
  exact congrArg Mor.range (e.shine_map Z X f)

end Emits
end Knit
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

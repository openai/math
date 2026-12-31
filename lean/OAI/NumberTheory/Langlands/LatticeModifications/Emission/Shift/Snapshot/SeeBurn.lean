module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.See
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Feed
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-!
# Burning bare emissions from snapshots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT _root_.Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable [HallLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]

theorem Shift.Snapshot.emits {σ : Type} [Fintype σ] {d : σ → ℕ}
    {t : Stencil σ F} (z : k.Snapshot F m n r d t)
    (h : k.Air p q s F m n r)
    (ok : (x.see U F m z.src).Fits)
    (covers : t.Covers F.cone)
    (enters : t.route.Enters (orthant σ) F.cone)
    (c) :
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r
      ((bareDepot K c).emit k F m n) := by
  let a := h.src.choose_spec.polished
  let b' := h.tgt.choose_spec.polished
  obtain ⟨sp⟩ := z.splice h
  refine Projector.ignite_common (H := Flash.combined b (y.lot V F n).H)
    (h.src_dense c) (h.tgt.ready.seated c)
    (h.src.bench c) (h.tgt.bench c)
    (a.feeds c z.left) (b'.feeds c z.right)
    (z.left.high a.toStocked enters) (z.right.high b'.toStocked enters)
    covers h.tailwind.admits
    h.plugged.flash.left_scales one_pos (Flash.right_scales ..) one_pos
    (sp.yoke _ h.plugged ok) ?_
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

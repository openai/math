module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActDesc

/-!
# Fixed-action level

Given a subgroup of colors, take its fixed system with pure time action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Refrain

open ArithmeticIntersections Arith Filter Topology WireSys SubRightAct
open scoped Ac

variable {G : Type} [Group G]
variable (J : Subgroup G)

abbrev K : Subgroup (TimeGroup G) :=
  J.map (MonoidHom.inr _ _)

theorem mem_K {z : TimeGroup G} :
    z ∈ K J ↔ z.1 = 1 ∧ z.2 ∈ J := by
  constructor
  · rintro ⟨g,hg,rfl⟩; exact ⟨rfl,hg⟩
  · rintro ⟨t,hg⟩; exact ⟨_,hg,Prod.ext t.symm rfl⟩

theorem finite_K [Finite J] : (K J : Set (TimeGroup G)).Finite :=
  (Set.toFinite (J : Set G)).image _

def embed : TimeGroup J →* TimeGroup G :=
  (MonoidHom.id _).prodMap J.subtype

def project : TimeGroup G →* TimeGroup Unit :=
  (MonoidHom.id _).prodMap 1

def inject : TimeGroup Unit →* TimeGroup G :=
  (MonoidHom.id _).prodMap 1

theorem surj : Function.Surjective (project (G := G)) :=
  fun z ↦ ⟨inject z, rfl⟩

theorem continuous_project [TopologicalSpace G] : Continuous (project (G := G)) :=
  continuous_fst.prodMk continuous_const

variable {R : Arith} [R.NeutralTensor] (D : R.wires.SubRightAct (TimeGroup G))

def fixed : R.wires.SubRightAct (TimeGroup Unit) :=
  (D.comp (embed J)).desc project surj

theorem sub_fixed : (fixed J D).sub = D.fix (K J) := by
  rw [fixed,sub_desc,fix_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [SetLike.mem_coe,mem_K]
    change project y = 1 at hy
    exact ⟨congrArg Prod.fst hy,y.2.prop⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨(1,⟨g,hg⟩),show project _ = 1 from rfl,rfl⟩

theorem fiber_fixed : (fixed J D).sub = D.fiber.fix J := by
  rw [sub_fixed,fiber,fix_comp]
  rfl

theorem sub_le : (fixed J D).sub ≤ D.sub := sub_fixed J D ▸ D.fix_le _

theorem eval {X} {p : R.wires.pred X} (hp : (fixed J D).sub.mem p)
    {z : TimeGroup G} (hz : z.2 ∈ J) :
    D.eval z p = (fixed J D).eval (project z) p := by
  let g : TimeGroup J := (z.1, ⟨z.2,hz⟩)
  rw [fixed, show project z = project g from rfl, (D.comp (embed J)).eval_desc project surj g hp,
    eval_comp, show embed J g = z from rfl]

theorem time_eval {X} {p : R.wires.pred X} (hp : (fixed J D).sub.mem p)
    (u) : D.eval (inject u) p = (fixed J D).eval u p :=
  eval J D hp (z := inject u) J.one_mem

theorem scales (h : D.ScalesDegree) : (fixed J D).ScalesDegree := by
  intro z X p hp
  rw [← time_eval J D hp, h _ (sub_le J D hp)]
  rfl

theorem le : fixed J D ≤ D.comp inject := by
  refine le_iff.mpr ⟨sub_le J D, ?_⟩
  intro z X p hp
  rw [eval_comp,time_eval J D hp]

theorem continuous [TopologicalSpace G] (h : D.IsContinuous) :
    (fixed J D).IsContinuous :=
  (h.comp inject (continuous_fst.prodMk continuous_const)).of_le (le J D)

end OAI.NumberTheory.Langlands.FundamentalCurve.Refrain

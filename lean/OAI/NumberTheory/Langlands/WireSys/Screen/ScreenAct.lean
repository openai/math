module

public import OAI.NumberTheory.Langlands.WireSys.Screen.ScreenDetect
public import OAI.NumberTheory.Langlands.WireSys.Act
import OAI.NumberTheory.Langlands.WireSys.Screen.ScreenExtend

/-!
# Interval action extends motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

namespace Screen

variable {e : R.Emb S} (N : Screen e) {A : N.base.cat}
variable {K : Type*} [Monoid K]

/-- Interval action extends wire action (on the same cuts under beam identification). -/
def Moves (a : S.RightAct K) (b : N.fieldSys.RightAct K) : Prop :=
  ∀ k {X} (x : S.pred X), N.beam (a.act k x) = b.act k (N.beam x)

variable {a : S.RightAct K}

theorem exists_moves [HasWireExtensions.{u}] (h : e.range ≤ a.fix Set.univ) :
    ∃ b, N.Moves a b := by
  have ext (k : K) : (a.act k).comp e = e := Emb.ext fun x => h ⟨x,rfl⟩ k trivial
  choose g hg using fun k => N.extend (ext k)
  refine ⟨⟨g, ?_, ?_⟩, hg⟩
  · refine Emb.ext fun {A} p => ?_
    obtain ⟨_,_,i,q,hi,hq⟩ := N.base.dense A
    exact N.lift_injective hi hq (by rw [N.lift_emb (hg 1), a.act_one_app]; rfl)
  · refine fun k l => Emb.ext fun {A} p => ?_
    obtain ⟨_,_,i,q,hi,hq⟩ := N.base.dense A
    exact N.lift_injective hi hq (by rw [N.lift_emb (hg (k*l)), Emb.comp_app, N.lift_emb (hg l),
      N.lift_emb (hg k), a.act_mul_app])

namespace Moves

variable {N} {b : N.fieldSys.RightAct K} (m : N.Moves a b)
include m

theorem lift {B} (k : K) (i : Mor B (N.base.wire X)) (q : Mor B A)
    (p : N.fieldSys.pred A) :
    N.lift i q (b.act k p) = a.act k (N.lift i q p) :=
  N.lift_emb (m k) i q p

theorem unique {c} (m' : N.Moves a c) : b = c := by
  refine RightAct.ext fun _ => Emb.ext fun {A} p => ?_
  obtain ⟨_,_,i,q,hi,hq⟩ := N.base.dense A
  exact N.lift_injective hi hq (by rw [m.lift, m'.lift])

theorem continuous [TopologicalSpace K] (ha : a.IsContinuous) : b.IsContinuous := by
  intro A p
  obtain ⟨_,_,i,q,hi,hq⟩ := N.base.dense A
  apply N.continuous_of_lift hi hq
  simp only [m.lift]
  exact ha _

theorem lift_fix {B} {i : Mor B (N.base.wire X)} {q : Mor B A} (hi : i.Monic) (hq : q.Epic)
    (s : Set K) (p : N.fieldSys.pred A) :
    (a.fix s).mem (N.lift i q p) ↔ (b.fix s).mem p := by
  simp only [RightAct.mem_fix, ← m.lift, (N.lift_injective hi hq).eq_iff]

theorem liesIn_fix (s : Set K) (p : N.fieldSys.pred A) :
    N.LiesIn (a.fix s) p ↔ (b.fix s).mem p := by
  obtain ⟨_,_,i,q,hi,hq⟩ := N.base.dense A
  exact ⟨fun h => (m.lift_fix hi hq s p).mp (h i q hi hq),
    fun h _ _ _ _ hi hq => (m.lift_fix hi hq s p).mpr h⟩

theorem rise_range (h : e.range = a.fix Set.univ) : N.rise.range = b.fix Set.univ := by
  ext
  rw [← N.liesIn_ground, h, m.liesIn_fix]

end Moves
end Screen
end OAI.NumberTheory.Langlands.WireSys

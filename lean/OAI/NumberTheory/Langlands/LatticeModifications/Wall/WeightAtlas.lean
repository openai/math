module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight

/-!
# Weighted étale chart
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {D : Setting R} {O P : Layer S}

namespace Reading

variable (r : Reading D O) (ν : D.Trace)

def table {A : R.Alg} [PerfectRing A R.p] {β : Type}
    (i : Inspector S A) (f : O.sp A → β) :
    LocallyConstant D.Stone β :=
  ⟨fun d => f (r.pick i d), by
    have h : IsLocallyConstant (r.pick i) := IsLocallyConstant.iff_isOpen_fiber.mpr (r.lc i)
    exact h.comp f⟩

@[simp] lemma table_apply {A : R.Alg} [PerfectRing A R.p] {β : Type}
    (i : Inspector S A) (f : O.sp A → β) (d) :
    r.table i f d = f (r.pick i d) := rfl


structure WeightAtlas where
  U : Space R.k
  q : U ⟶ S.atlas O.level
  ι : Type
  [ft : Fintype ι]
  σ : ι → (U ⟶ O.sp)
  w : ι → ℝ
  chart : PQPChart q
  surj : Function.Surjective (Space.ptMap q)
  over (j) : σ j ≫ O.spBase = q
  nonneg (j) : 0 ≤ w j
  total : ∑ j, w j = ν 1
  formula (u : U R.home) (i : Inspector S R.home)
    (e : (S.forget le_top).app i.x = q.app u)
    (f) :
    ν (r.table i f) = ∑ j, w j * f ((σ j).app u)

attribute [instance] WeightAtlas.ft

end Reading

class WeightAtlasAPI (R : Roster) : Prop where
  inspect {S : Shape R} {l : ℕ} (x : S.atlas l R.home) :
    ∃ i : Inspector S R.home, (S.forget le_top).app i.x = x
  atlas {S : Shape R} {D : Setting R} {O : Layer S}
    (r : Reading D O) {ν : D.Trace} :
    O.Valid → D.Balanced ν → Nonempty (r.WeightAtlas ν)

namespace Reading.WeightAtlas

variable [WeightAtlasAPI R] {r : Reading D O} {s : Reading D P} {ν : D.Trace}

lemma coherence (g : O.Map P) (hg : g.Reads r s)
    (M : r.WeightAtlas ν) (N : s.WeightAtlas ν)
    (x : M.U R.home) (y : N.U R.home)
    (e : (S.forget g.le).app (M.q.app x) = N.q.app y)
    (f : P.sp R.home → ℝ) :
    ∑ j, M.w j * f (g.sp.app ((M.σ j).app x)) =
      ∑ j, N.w j * f ((N.σ j).app y) := by
  obtain ⟨i,h⟩ := WeightAtlasAPI.inspect (M.q.app x)
  refine (M.formula x i h (f ∘ g.sp.app)).symm.trans ?_
  rw [← N.formula y i]
  · congr 1
    ext d
    exact congrArg f (hg i d)
  · rw [← e,← h,S.forget_forget]

end Reading.WeightAtlas

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

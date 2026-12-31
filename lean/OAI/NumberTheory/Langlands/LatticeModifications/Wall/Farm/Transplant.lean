module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param

/-!
# Transporting vertical geometry to a finer farm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
open AG CategoryTheory Space

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
  {IU : Type} [Fintype IU] [DecidableEq IU] {U : Shape (.mk G IU)}
  {O : Layer S} {L : Layer T} {B : Layer U}
  {M : Farm O} {N : Farm L} {P : Farm B}

def supp (M : Farm O) (d : VDivR M.param) : Set M.special.space.Pt :=
  ptMap M.spIncl ⁻¹' VDivR.supp d

/-- Every point in support of a fee is visible on the special fiber. -/
def Sees (M : Farm O) : Prop :=
  ∀ ⦃d : VDivR M.param⦄, VDivR.Eff d → VDivR.supp d ⊆ Set.range (ptMap M.spIncl)

@[ext] structure Transplant (M : Farm O) (N : Farm L) where
  fee : VDivR M.param →ₗ[ℝ] VDivR N.param
  sp : N.special.space ⟶ M.special.space
  map : GD.Map N.special.gd M.special.gd sp

namespace Transplant

@[simps] def id (M : Farm O) : Transplant M M :=
  ⟨.id,𝟙 _,GD.refl _⟩

@[simps] def comp (g : Transplant N P) (f : Transplant M N) : Transplant M P :=
  ⟨g.fee.comp f.fee,g.sp ≫ f.sp,g.map.trans f.map⟩

@[simp] lemma id_comp (f : Transplant M N) : (id N).comp f = f := rfl
@[simp] lemma comp_id (f : Transplant M N) : f.comp (id M) = f := rfl


lemma comp_assoc {IV : Type} [Fintype IV] [DecidableEq IV] {V : Shape (.mk G IV)} {C : Layer V} {Q : Farm C}
    (g : Transplant P Q) (h : Transplant N P) (f : Transplant M N) :
    (g.comp h).comp f = g.comp (h.comp f) := rfl

/-- Preserve the support and class of vertical fees -/
structure OK (f : Transplant M N) : Prop where
  rational {d} : RealCoeff.Rational d → RealCoeff.Rational (f.fee d)
  eff {d} : VDivR.Eff d → VDivR.Eff (f.fee d)
  scalar : ∃ c : ℚ, 0 < c ∧ f.fee (VDivR.scalar _) = c • VDivR.scalar _
  supp {d} : VDivR.Eff d → N.supp (f.fee d) = ptMap f.sp ⁻¹' M.supp d
  cl (d) : N.cl (f.fee d) = EPicR.pull f.map (M.cl d)

lemma ok_id : (id M).OK where
  rational h := h
  eff h := h
  scalar := ⟨1,zero_lt_one,(one_smul ..).symm⟩
  supp _ := by ext p; simp
  cl _ := (EPicR.pull_id _).symm

lemma OK.comp {f : Transplant M N} {g : Transplant N P} (b : g.OK) (a : f.OK) :
    (g.comp f).OK where
  rational h := b.rational (a.rational h)
  eff h := b.eff (a.eff h)
  scalar := by
    obtain ⟨c,hc,cx⟩ := a.scalar
    obtain ⟨d,hd,dx⟩ := b.scalar
    exact ⟨c*d,mul_pos hc hd,by simp [cx,dx,mul_smul]⟩
  supp h := by
    ext p; simp [b.supp (a.eff h),a.supp h,ptMap_comp]
  cl _ := by simp [b.cl,a.cl]; exact (EPicR.pull_comp g.map f.map _).symm

end Transplant
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

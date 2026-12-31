module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course.Current
public import OAI.NumberTheory.Langlands.AG.ECy.Cap

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
Course cap functoriality.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  [ChartChow k] [ChartDimAPI k] [ECyAPI k]
variable {X Y T G U V : Space k}

namespace Course

variable {r : G ⟶ T} {α : Op r} {n m : ℤ} (c : Course α (m - n))
variable {f : X ⟶ T} {g : Y ⟶ T}
  {i : Y ⟶ X} {p : U ⟶ X} {q : V ⟶ Y} {a : U ⟶ G} {b : V ⟶ G}

include c

omit [ChartChow k] [ECyAPI k] in
lemma dim_aboard (s : IsPullback a p r f) (hx : Charted X) :
    DimLE U m ↔ DimLE X n :=
  (c.base s).dim hx (by omega)

lemma cable
    (hx : Charted X) (dx : DimLE X n) (s : IsPullback a p r f)
    (hy : Charted Y) (dy : DimLE Y n) (t : IsPullback b q r g)
    (hi : PQPProper i) (e : i ≫ f = g) :
    ∃ j : V ⟶ U, j ≫ a = b ∧ PQPProper j ∧ ∀ z : ECy Y n,
      ECy.cap (α.base s) m (ECy.push i z) =
        ECy.push j (ECy.cap (α.base t) m z) := by
  subst g
  obtain ⟨j,h,e⟩ : ∃ j, IsPullback j q p i ∧ j ≫ a = b :=
    ⟨_,t.of_right' s, s.lift_fst ..⟩
  subst b
  refine ⟨j,rfl,hi.base h.flip,fun z => ?_⟩
  rw [ECy.cap_push hx (c.stays s hx) hy (c.stays t hy) (c.base s).rep
    ((c.dim_aboard s hx).mpr dx) ((c.dim_aboard t hy).mpr dy)
    (by simpa using (c.base s).degree) hi h, Op.base_base]

end Course

/-- A functional respecting all covers by top pullbacks. -/
def Pension {n : ℤ} (I : ECy T n →ₗ[ℚ] ℝ)
    {r : G ⟶ T} (α : Op r) (a : U ⟶ G) {m : ℤ} (P : ECy U m →ₗ[ℚ] ℝ) : Prop :=
  ∀ ⦃Y : Space k⦄ ⦃g : Y ⟶ T⦄,
    Charted Y → DimLE Y n → PQPProper g →
  ∀ ⦃V : Space k⦄ ⦃b : V ⟶ G⦄ ⦃q : V ⟶ Y⦄ (s : IsPullback b q r g)
    (j : V ⟶ U), j ≫ a = b → PQPProper j →
  ∀ z : ECy Y n, P (ECy.push j (ECy.cap (α.base s) m z)) = I (ECy.push g z)

namespace Pension


variable {r : G ⟶ T} {α : Op r} {n m : ℤ} (c : Course α (m - n))
variable {a : U ⟶ G} {b : V ⟶ G}
variable {I : ECy T n →ₗ[ℚ] ℝ}

variable {P : ECy U m →ₗ[ℚ] ℝ}

lemma sub (h : Pension I α a P)
    (j : V ⟶ U) (e : j ≫ a = b) (hj : PQPProper j) :
    Pension I α b (P ∘ₗ ECy.push j) := by
  subst b
  intro Y g cy dy hg Z d q s k ek hk z

  rw [LinearMap.comp_apply, ← ECy.push_comp hk hj]
  exact h cy dy hg s _ (by rw [Category.assoc, ek]) (hk.comp hj) z

variable {f : X ⟶ T} {p : U ⟶ X}

lemma cap (h : Pension I α a P)
    (s : IsPullback a p r f) (hx : Charted X) (dx : DimLE X n) (hf : PQPProper f) (z) :
    P (ECy.cap (α.base s) m z) = I (ECy.push f z) := by
  simpa only [ECy.push_id] using h hx dx hf s (𝟙 _) (Category.id_comp _) (.of_isIso _) z

variable [CycleAPI k] [ChartNormalization k]
include c

lemma existsUnique (I : ECy T n →ₗ[ℚ] ℝ)
    (ht : PerfectQP T) (s : IsPullback a p r f)
    (hx : Charted X) (dx : DimLE X n) (hf : ClosedImm f) :
    ∃! P : ECy U m →ₗ[ℚ] ℝ, Pension I α a P := by
  have pp := PQPProper.of_closedImm hx ht.charted hf
  let e : ECy X n ≃ₗ[ℚ] ECy U m :=
    LinearEquiv.ofBijective _ ((c.base s).cap_bij hx dx (by omega))
  let P := I ∘ₗ ECy.push f ∘ₗ e.symm.toLinearMap
  have val (x) : P (e x) = I (ECy.push f x) := by simp [P]

  refine ⟨P,?_,?_⟩
  · intro Y g hy dy hg V b q t j ej _ z
    have rg : Set.range (ptMap g) ⊆ Set.range (ptMap f) := by
      rintro _ ⟨y,rfl⟩
      obtain ⟨v,rfl⟩ := (c.base t).surj y
      exact ⟨ptMap p (ptMap j v), by rw [← ptMap_comp, ← s.w, ← ptMap_comp,
        ← Category.assoc,ej,t.w,ptMap_comp]⟩
    obtain ⟨i,rfl⟩ := hf.exists_lift hy.reduced g rg
    have py : PerfectQP Y := hg.rep (.id_horiz _) ht
    have hi : PQPProper i :=
      ⟨py.rep hx _, .of_comp hg.separated, .of_comp hg.universallyClosed pp.separated⟩
    obtain ⟨j',ej',_,k⟩ := c.cable hx dx s hy dy t hi rfl
    have := (ChartedAPI.closed_base hf s.flip).mono
    obtain rfl : j = j' := (cancel_mono a).mp (ej.trans ej'.symm)
    rw [← k]
    exact (val _).trans (congrArg I (ECy.push_comp hi pp z).symm)
  · intro Q hQ
    ext u
    obtain ⟨x,rfl⟩ := e.surjective u
    exact (cap hQ s hx dx pp x).trans (val x).symm

end Pension
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

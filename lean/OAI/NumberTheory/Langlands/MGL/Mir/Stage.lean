module

public import OAI.NumberTheory.Langlands.MGL.Mir.Vector
import OAI.NumberTheory.Langlands.MGL.LastRow

/-!
# Stages of mirabolic expansion

The data at stage `k+1` is a function invariant by embedded GL(k,F) and
the rational column subgroup. It is determined by the last and zeroth column
Fourier coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL.Mir

open MeasureTheory.Langlands
open _root_.MeasureTheory
open scoped Matrix Classical

variable {F : Type} [Field F] [NumberField F] {n k : ℕ}

local notation "G" => MGL n (Adele F)
local notation "Row" => Fin k → F
local notation "Ψ" => AddCharacter (Adele F)

/-- Invariance required at stage k+1. -/
structure Stage (h : k+1 ≤ n) (f : G → ℂ) : Prop where
  cont : Continuous f
  inv (a : MGL k F) (g : G) : f (rat (embedUL (pre h) a) * g) = f g
  col_inv (v : Row) (g : G) : f (col h (vec v) * g) = f g

def slice (h : k+1 ≤ n) (f : G → ℂ) (g : G) (x : Vec k F) : ℂ :=
  f (col h x.val * g)

def proj (h : k+1 ≤ n) (μ : Measure (Vec k F)) (ψ : Ψ) (a : Row)
    (f : G → ℂ) (g : G) : ℂ :=
  coeff μ ψ a (slice h f g)

def act (a : MGL k F) : Vec k F →* Vec k F where
  toFun x := Vec.mk ((rat a).val *ᵥ x.val)
  map_one' := Vec.ext (by simp)
  map_mul' _ _ := Vec.ext (by simp [Matrix.mulVec_add])

section
variable (a : MGL k F)

theorem act_val (x) : (act a x).val = (rat a).val *ᵥ x.val := rfl

theorem act_cont : Continuous (act a) := by
  change Continuous (fun x : Vec k F => Vec.mk ((rat a).val *ᵥ x.val))
  fun_prop

theorem act_surj : Function.Surjective (act a) := by
  intro x
  refine ⟨act (a⁻¹) x, Vec.ext ?_⟩
  simp [act_val, Matrix.mulVec_mulVec]

theorem act_mem : vecRat ≤ vecRat.comap (act a) := by
  rintro _ ⟨v,rfl⟩
  refine ⟨a.val *ᵥ v, Vec.ext ?_⟩
  rw [act_val,Vec.val_mk,Vec.val_mk]
  ext1 i
  simp [Matrix.mulVec,dotProduct,vec,rat]

theorem char_act (ψ : Ψ) (x) : char ψ (eLast k F) (act a x) = char ψ (lastRow a) x := by
  unfold char
  rw [act_val, ← eLast_vec, Matrix.dotProduct_mulVec, ← row_rat]
  rfl

end

namespace Stage

variable {h : k+1 ≤ n} {f : MGL n (Adele F) → ℂ}
    {μ : Measure (Vec k F)} {ψ : AddCharacter (Adele F)}

theorem cont_slice (hf : Stage h f) (g) : Continuous (slice h f g) :=
  hf.cont.comp (((col_continuous h).comp Vec.continuous_val).mul continuous_const)

theorem periodic (hf : Stage h f) (g) : LeftPeriodic vecRat (slice h f g) := by
  rintro _ ⟨v,rfl⟩ x
  rw [slice,slice, Vec.val_mul,Vec.val_mk,col_add,mul_assoc,hf.col_inv]

theorem cov (hf : Stage h f) (hψ : ψ.IsGlobal) (hμ : IsPeriod vecRat μ)
    (a : MGL k F) (g : G) :
    proj h μ ψ (eLast k F) f (rat (embedUL (pre h) a) * g) =
      proj h μ ψ (lastRow a) f g := by
  let g' := rat (embedUL (pre h) a) * g
  refine (hμ.of_surjective hμ (act a) (act_cont a) (act_surj a) (act_mem a)
    (test_cont (hf.cont_slice g') ψ (eLast k F))
    (test_periodic hψ (hf.periodic g') _)).trans ?_
  unfold proj coeff
  congr 1
  funext x
  unfold g'
  rw [test,slice,slice,char_act,act_val, rat_emb, ← mul_assoc, ← embed_mul_col,
    mul_assoc, ← rat_emb, hf.inv]

theorem unique (hf : Stage h f) {g : G → ℂ} (hg : Stage h g)
    (hψ : ψ.IsGlobal) (hs : Separates ψ) (hμ : IsPeriod vecRat μ)
    (h0 : proj h μ ψ 0 f = proj h μ ψ 0 g)
    (h1 : proj h μ ψ (eLast k F) f = proj h μ ψ (eLast k F) g) :
    f = g := by
  funext x
  have he (a) : proj h μ ψ a f x = proj h μ ψ a g x := by
    by_cases ha : a = 0
    · rw [ha,h0]
    obtain ⟨b,rfl⟩ := exists_lastRow ha
    rw [← hf.cov hψ hμ, ← hg.cov hψ hμ, h1]
  simpa [slice] using coeff_unique hψ hs hμ (hf.cont_slice x) (hg.cont_slice x)
    (hf.periodic x) (hg.periodic x) he 1

end Stage

namespace Packet

open GroupTheory.Langlands

local notation "Γ" => (MGL k F ⧸ unip k F)

theorem countable : Countable Γ := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have : Countable (Matrix (Fin k) (Fin k) F) :=
    inferInstanceAs (Countable (Fin k → Fin k → F))
  have : Countable (MGL k F) := Units.val_injective.countable
  exact (leftMk_surjective _).countable

variable (h : k+1 ≤ n)
variable {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
variable {μ : Measure (Vec k F)}

theorem stage (p : Packet ψ W) : Stage h (series (pre h) W) :=
  ⟨p.series_cont _ h, p.series_inv _, p.series_col h⟩

theorem proj_eq (p : Packet ψ W) (hμ : IsPeriod vecRat μ) (a : Row) (g : G) :
    proj h μ ψ a (series (pre h) W) g =
      ∑' γ : Γ, if lastRow (leftOut γ) = a then term (pre h) W γ g else 0 := by
  have : Countable Γ := countable
  refine Eq.trans ?_ (coeff_series p.global hμ _ (p.summable_term (pre h) h g) a)
  unfold proj
  congr 1
  funext x
  exact tsum_congr fun γ => p.term_col h γ x.val g

theorem proj_zero (p : Packet ψ W) (hμ : IsPeriod vecRat μ) (hk : 0 < k) :
    proj h μ ψ 0 (series (pre h) W) = 0 := by
  funext g
  rw [p.proj_eq h hμ]
  simp [lastRow_ne_zero hk.ne']

theorem proj_last {k} (h : k+1+1 ≤ n) (p : Packet ψ W)
    {μ : Measure (Vec (k+1) F)} (hμ : IsPeriod vecRat μ) :
    proj h μ ψ (eLast _ _) (series (pre h) W) = series (pre (pre h)) W := by
  funext g
  rw [p.proj_eq h hμ, ← p.restricted (pre h)]
  simp only [mem_mirab]

end Packet
end OAI.NumberTheory.Langlands.MGL.Mir

module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CGalPat
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAdOp
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic

/-!
# Complex test families of eigen-symbols carrying a Galois action
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p : Primes}

variable (P : GalPat p)

abbrev Family (m : Lvl) (t : Test ℂ GLAd) :=
  Fin 2 × t.IX → Scalar (K m) ℂ

structure Valid (f : NF 0) (r : GR GQ ℂ) {m : Lvl} {t : Test ℂ GLAd}
    (x : Family m t) : Prop where
  columns (i) : t.AreColumns (raw ℂ ℂ) fun j => (x (i, j)).val
  eigen (ij) : ∀ᶠ v in cofinite,
    GLAd.opT (raw ℂ ℂ) v (x ij).val = f.T v • (x ij).val ∧
    GLAd.opS (raw ℂ ℂ) v (x ij).val = f.S v • (x ij).val
  gal (i j g) : P.cx m g (Scalar.restrict (x (i, j))) =
    ∑ a, (r g).val a i • Scalar.restrict (x (a, j))

open Matrix

variable {m : Lvl} {t : Test ℂ GLAd} {f : NF 0}
variable (s : GL (Fin 2) ℂ)

def slice (f : NF 0) (i : Fin 2) : f.gl.Hom' (raw ℂ ℂ) :=
  ⟨P.symbol.comp (LinearMap.pi fun a => s.val a i • f.incl.toLinearMap), fun g =>
    LinearMap.ext fun v => by
      change P.symbol (fun a => s.val a i • f.incl (f.gl.ρ g v)) =
        shift g (P.symbol (fun a => s.val a i • f.incl v))
      simp only [← P.symbol_ρ, f.incl.map_ρ, map_smul]⟩

variable (h : K m ≤ t.ker) (u : t.Hom f.gl)

def realize (h : K m ≤ t.ker) (u : t.Hom f.gl) : Family m t :=
  fun (i, j) => P.toSymbol _ fun a =>
    s.val a i • (⟨_, f.incl.mem_Fixed (f.gl.Fixed_anti h (show t.column u j ∈ _ from
      t.hom_mem_fixed u _))⟩ : (A.rep 2).Fixed _)

lemma realize_val (i j) :
    (realize P s h u (i, j)).val = slice P s f i (t.column u j) := rfl

lemma realize_es (i j a) :
    ((P.es m (Scalar.restrict (realize P s h u (i, j)))) a).val =
      s.val a i • f.incl (t.column u j) := by
  rw [realize, P.restrict_toSymbol, LinearEquiv.apply_symm_apply]
  rfl

lemma smul_realize (c : ℂ) :
    c • realize P s h u = realize P s h (c • u) := by
  refine funext fun (i, j) => Subtype.ext ?_
  rw [Pi.smul_apply, Submodule.coe_smul_of_tower, realize_val, realize_val, ← map_smul]
  rfl

lemma realize_ne (hu : u ≠ 0) : realize P s h u ≠ 0 := by
  obtain ⟨a, i, hn⟩ : ∃ a i, s.val a i ≠ 0 := by
    by_contra! hn
    exact Units.ne_zero s (Matrix.ext hn)
  intro e
  refine hu (t.column_ext fun j => Subtype.ext ?_)
  have he : s.val a i • f.incl (t.column u j) = 0 := by
    rw [← realize_es P s h u, e, Pi.zero_apply, map_zero, map_zero]
    rfl
  exact (smul_eq_zero.mp he).resolve_left hn

variable {D : NF 0 → GR GQ ℂ} {r : GR GQ ℂ}

lemma realize_gal (hsup : P.Supports D) (hc : r.change s = D f) (i j g) :
    P.cx m g (Scalar.restrict (realize P s h u (i, j))) =
      ∑ a, (r g).val a i • Scalar.restrict (realize P s h u (a, j)) := by
  have hm : (D f g).val * s.val = s.val * (r g).val :=
    congrArg Units.val (show D f g * s = s * r g by rw [← hc, GR.change_apply]; group)
  refine (P.es m).injective (funext fun b => Subtype.ext ?_)
  rw [hsup f]
  · simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, realize_es]
    simp only [smul_comm ((r g).val _ i) (s.val b _), smul_smul, ← Finset.sum_smul,
      ← Matrix.mul_apply, hm]
  · intro a
    rw [realize_es]
    exact Submodule.smul_mem _ _ (t.column u j).prop

variable [Packets]

lemma realize_valid (hsup : P.Supports D) (hc : r.change s = D f) :
    Valid P f r (realize P s h u) where
  columns i := t.ρ_column (t.homMap (slice P s f i) u)
  eigen := by
    rintro ⟨i, j⟩
    filter_upwards [f.good_cofinite, R.eventually_single _ t.ker_co.nhds]
      with v hg hk
    have hv := Test.AreColumns.fixedAt (t.ρ_column u) hk j
    simp only [realize_val, ← map_smul, ← f.T_gl hv, ← f.S_gl hg (t.column u j)]
    let a := (slice P s f i).pull (GLAd.single v)
    exact ⟨(GLq.map_T a _).symm, (GLq.map_S a _).symm⟩
  gal := realize_gal P s h u hsup hc

include h in
theorem valid_exists (hm : 0 < t.mult f.gl)
    (hsup : P.Supports D) (hc : r.change s = D f) :
    ∃ x : Family m t, x ≠ 0 ∧ ∀ c : ℂ, Valid P f r (c • x) := by
  have := (t.mult_pos f.gl_ai.adm).mp hm
  obtain ⟨u, hu⟩ := exists_ne (0 : t.Hom f.gl)
  exact ⟨_, realize_ne P s h u hu, fun c => by
    rw [smul_realize]
    exact realize_valid P s h _ hsup hc⟩


end Pat.MZ
end OAI.NumberTheory.Transcendence.Modularity

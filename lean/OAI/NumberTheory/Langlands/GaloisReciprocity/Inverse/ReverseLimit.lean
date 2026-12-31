module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Interpolation
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.PNT.PNTDensity

/-!
# Frobenius interpolation criterion

`prop:reverse-limit`, arbitrary base and precision set. Input phrased
directly as functions on absolute Galois, measuring span by cardinality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open LinearAlgebra.Langlands

open _root_.Filter integers

variable {F : Type} [Field F] [NumberField F]
variable (S : Set (FinPlace F))

/-- Interpolation conditions on a class function. -/
structure Fits {R : Type} (t : FinPlace F → ℕ → R) (f : AbsGal F → R) : Prop where
  central (x y) : f (x * y) = f (y * x)
  inertia (v : FinPlace F) (hv : v ∈ S) (x) (g) : g ∈ AbsGal.inertia v.Comp →
    f (x * v.loc.galMap g) = f x
  powers (v : FinPlace F) (hv : v ∈ S) (m : ℕ) : 0 < m → f (v.aFrob^m) = t v m

variable {L K : Type}
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (t : FinPlace F → ℕ → integers L) (i : integers L →+* integers K)
  (d : ℕ)

/-- Finite-precision hypothesis using a possibly larger local ring.
`d` is a bound on translation rank (n² in P8). -/
def Approx (k : ℕ) : Prop :=
  ∃ f : AbsGal F → ResRing K k, IsLocallyConstant f ∧
    Fits S (fun v m => reduce K k (i (t v m))) f ∧
    let T := Submodule.span (ResRing K k) (Set.range fun y x => f (x*y))
    Finite T ∧ Nat.card T ≤ Nat.card (ResRing K k) ^ d

/-- Characteristic-zero interpolation function. -/
structure Interpolated (f : AbsGal F → integers L) : Prop extends Fits S t f where
  continuous : Continuous f
  unique (g : AbsGal F → integers L) : Continuous g → Fits S t g → g = f
  rank {E : Type} [Field E] (j : integers L →+* E) :
    Module.rank E (Submodule.span E (Set.range fun y x => j (f (x*y)))) ≤ d

variable {S}

private lemma Fits.at_frob {R : Type} {u : FinPlace F → ℕ → R} {f : AbsGal F → R}
    (h : Fits S u f) {v} (hv : v ∈ S) (x) :
    f (x * v.aFrob * x⁻¹) = u v 1 := by
  rw [h.central, inv_mul_cancel_left]
  simpa using h.powers v hv 1 (by decide)

private lemma sep {x y : integers K} (h : ∃ᶠ n in atTop, reduce K n x = reduce K n y) : x = y := by
  refine eq_of_reduce_eq fun n _ => ?_
  obtain ⟨m, hm, hn⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
  exact reduce_eq_iff_dist.mpr ((reduce_eq_iff_dist.mp hm).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (norm_uniformizer_lt_one K).le hn))

omit [NumberField F] [LocalFld L] [LocalFld K] in
private lemma rank_after (v : AbsGal F → integers L)
    (hi : Function.Injective i)
    (h : Module.rank K (Submodule.span K
      (Set.range fun y x => (i (v (x*y)) : K))) ≤ d)
    {E : Type} [Field E] (j : integers L →+* E) :
    Module.rank E (Submodule.span E
      (Set.range fun y x => j (v (x*y)))) ≤ d := by
  rw [rank_le_nat_iff_eval_det] at h ⊢
  intro y x
  let M := Matrix.of fun a b => v (x a * y b)
  let b : integers L →+* K := (integers K).subtype.comp i
  have hm : (b.mapMatrix M).det = 0 := h y x
  have hb : Function.Injective b := Subtype.val_injective.comp hi
  have hm' : M.det = 0 := hb (by rw [b.map_det, hm, map_zero])
  change (j.mapMatrix M).det = 0
  rw [← j.map_det, hm', map_zero]

/-- Interpolation from finite tables. -/
theorem reverse_limit [PNT.FrobeniusDensity]
    (hS : S ∈ degreeOne F) (hi : Function.Injective i) (hc : Continuous i)
    (h : ∃ᶠ k in atTop, Approx S t i d k) :
    ∃ f, Interpolated S t d f := by
  have hd : Dense {σ : AbsGal F | ∃ v ∈ S, ∃ g, σ = g * v.aFrob * g⁻¹} :=
    PNT.FrobeniusDensity.dense_arithmetic hS
  let I := {k : ℕ // Approx S t i d k}
  choose f lf hf sf using fun k : I => k.property
  let p := fun (k : I) x => reduce K k.val (i x)
  have hs : ∀ x y, (∀ k, p k x = p k y) → x = y :=
    fun _ _ he => hi (sep (h.mono fun k hk => he ⟨k, hk⟩))
  obtain ⟨v, cv, pv⟩ := lift_dense p
    (fun _ => (isLocallyConstant_reduce K _).comp_continuous hc)
    hs f lf (hd.mono (by
      rintro _ ⟨w, hw, x, rfl⟩
      exact ⟨t w 1, fun k => ((hf k).at_frob hw x).symm⟩))
  have hv : Fits S t v := {
    central x y := hs _ _ fun k => by rw [pv, pv, (hf k).central]
    inertia w hw x g hg := hs _ _ fun k => by rw [pv, pv, (hf k).inertia w hw x g hg]
    powers w hw m hm := hs _ _ fun k => (pv k _).trans ((hf k).powers w hw m hm)
  }
  refine ⟨v, hv, cv, fun g cg hg => ?_, rank_after i d v hi ?_⟩
  · funext x
    refine closure_minimal ?_ (isClosed_eq cg cv) (hd x)
    rintro _ ⟨w, hw, y, rfl⟩
    exact (hg.at_frob hw y).trans (hv.at_frob hw y).symm
  · refine rank_le_of_reductions (integers K).subtype cosets_finite
      (fun y x => i (v (x*y))) fun N => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt N (one_lt_resCard K)
    obtain ⟨k, hk, hkn⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
    refine ⟨_, inferInstance, reduce K k, reduce_surjective K k, ?_, ?_⟩
    · rw [ResRing.card]
      exact hn.trans_le (pow_le_pow_right₀ (one_lt_resCard K).le hkn)
    · have he : (fun y x => reduce K k (i (v (x*y)))) = fun y x => f ⟨k, hk⟩ (x*y) :=
        funext fun _ => funext fun _ => pv ⟨k, hk⟩ _
      rw [he]
      exact sf ⟨k, hk⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

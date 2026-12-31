module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Cocycle
public import OAI.NumberTheory.Langlands.LocalWD.Away.Invisible
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.LocalWD.Away.Monodromy
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Kummer parameter away from p

Using Kummer towers of a uniformizer gives exactly a cocycle
extending a tame coordinate. We also allow towers on any element
of positive valuation (e.g. for compatibility with restriction).

Nonvanishing on inertia follows formally from nontriviality of
the Kummer class even after multiplying by a nonzero integer.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open ArithmeticGeometry.Langlands

open Filter Topology WeilDegree LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

variable (s : KummerSystem K p) (hx : ‖s.x‖ < 1)

include hx in
private theorem nontrivial (m : ℕ) (hm : m ≠ 0) (a : ℤ_[p])
    (h : ∀ g, s.c g * m + a = (cyclo K p g).val * a) : False := by
  let x := s.x ^ m
  have hi : 0 < ordInt x := by
    apply WithTop.coe_lt_coe.mp
    rw [coe_ordInt (pow_ne_zero m s.ne_zero)]
    apply ord_pos.mpr
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx hm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ordInt x)
    (show (1 : ℤ) < p by exact_mod_cast (Fact.out (p := p.Prime)).one_lt)
  let b := s.u n ^ m / s.ζ a n
  have hb : b ∈ Set.range (algebraMap K (AlgClosure K)) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro g
    dsimp only [b]
    rw [map_div₀, map_pow, s.spec, mul_pow, s.act_ζ, ← h, s.ζ_add, ← s.ζ_mul_natCast,
      mul_div_mul_left _ _ (s.ζ_ne _ n)]
  obtain ⟨y, hy⟩ := hb
  have he : y ^ (p ^ n) = x := by
    apply (algebraMap K (AlgClosure K)).injective
    rw [map_pow, hy]
    dsimp only [b, x]
    rw [div_pow, s.ζ_pow, div_one, pow_right_comm _ m, s.pow_u, map_pow]
  have hd : (p : ℤ) ^ n ∣ ordInt x := by
    rw [← he, ← zpow_natCast, ordInt_zpow, Nat.cast_pow]
    exact dvd_mul_right _ _
  exact (Int.le_of_dvd hi hd).not_gt hn

def incl : ℤ_[p] →+* QpBar p :=
  (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom

private lemma incl_injective : Function.Injective (incl (p := p)) :=
  (algebraMap ℚ_[p] (QpBar p)).injective.comp Subtype.val_injective

/-- The Kummer cocycle with values in the coefficients. -/
def parameter (w : LocalWeil K) : QpBar p :=
  incl (s.c (toGalois K w))

variable (hχ : ∀ w, incl (cyclo K p (toGalois K w)).val = normChar _ _ w)
include hx hχ

lemma isParameter : IsParameter (parameter s) := by
  have hc : Cocycle (parameter s) := by
    intro g h
    rw [parameter, map_mul, s.mul, map_add, map_mul, hχ]
    rfl
  refine ⟨hc, ?_⟩
  by_contra hf
  have he := hc.cross (not_frequently.mp hf |>.mono fun _ h => not_not.mp h)
  let F := frob (LocalWeil K)
  have hq : 1 < q (LocalWeil K) := one_lt_q
  apply nontrivial s hx (q (LocalWeil K) - 1) (by omega) (s.c (toGalois K F))
  intro g
  refine (denseRange_toGalois K).induction_on g (isClosed_eq
    ((s.continuous.mul continuous_const).add continuous_const)
    (((Units.continuous_val (M := ℤ_[p])).comp (cyclo K p).continuous).mul continuous_const))
    (fun w => ?_)
  apply incl_injective
  rw [map_add, map_mul, map_natCast, Nat.cast_sub hq.le, Nat.cast_one, map_mul, hχ]
  have hF : normChar _ (QpBar p) F = q (LocalWeil K) := by simp [F]
  rw [← hF, ← parameter, ← parameter, he]
  ring

/-- Existence of a Deligne realization for any Kummer system of an element
of positive valuation. -/
theorem exists_deligne (hne : (resChar K).val ≠ p)
    {V : FRep (QpBar p) (AbsGal K)} (hV : V.IsContinuous) :
    ∃ D, Realizes (parameter s) (V.comp (toGalois K).toMonoidHom) D := by
  have hp : ‖(p : QpBar p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap'']
    exact Padic.norm_p_lt_one
  obtain ⟨H, ho, hk⟩ := exists_open_detect hV hp
  let t (w : LocalWeil K) : ℚ_[p] := s.c (toGalois K w)
  have ht : Continuous t :=
    (Isometry.of_dist_eq (f := ((↑) : ℤ_[p] → ℚ_[p])) (fun _ _ => rfl)).continuous.comp
      (s.continuous.comp (toGalois K).continuous)
  refine monodromy (isParameter s hx hχ) _
    (inertia _ ⊓ H.comap (toGalois K).toMonoidHom)
    ((isOpen_inertia _).inter (ho.preimage (toGalois K).continuous))
    inf_le_left ?_ t ht (fun _ => rfl) ((continuous_algebraMap _ _).comp ht)
    (fun x f => (hV x f).comp (toGalois K).continuous)
  intro w hw hz
  apply hk (toGalois K w) hw.2
  exact invisible s hx _ ((LocalWeil.mem_inertia _).mp hw.1)
    (incl_injective (hz.trans (map_zero _).symm)) hne

end OAI.NumberTheory.Langlands.LocalWD.Away

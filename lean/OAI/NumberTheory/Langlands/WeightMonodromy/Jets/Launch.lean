module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Scatter
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Filament

/-!
# Launch a moving wing

Apply the complementary scalar to read each wingbox inside a (possibly
very long) stack. The coordinate maps to be tested there are polynomial
in the moved Teichmüller parameter. This file reduces finite motion
to wiring just those polynomial stack readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

open EN Sight Adic Mesh MT NumberField
open scoped Echo.Console

variable {p : ℕ} [Fact p.Prime] {K : GField}
    {d : Drift p} {q : d.Trial}
    {B : Bank} {O : Optic B p .base} [Echo.Console B] [EmErrorTheorem]

local notation "T" => AinfOrder p K
local notation "A" => AinfC p

/-- Wiring polynomial requests from a stack tone. -/
def Roll (R : Reed O) (j : JAction B.geo q.J.h) : Prop :=
  ∀ {K : GField} {σ : K →+* Cp p} (w : Wing q σ)
    (m : Marker K.G) (n : ℕ) (t : ℝ) (_ : 0 ≤ t) (i : q.Ω → 𝓞 K →+ A),
    (∀ x, ∃ f : Polynomial A, ∀ s, i s x = f.eval (w.z s)) →
    Wired j (fun s => (R.tone n (vane m (q.τ s * t))).run (i s))

open Polynomial in
omit [EmErrorTheorem] in
private lemma poly (f : T →ₗ[A] A) (g : Polynomial T) (t : T) :
    ∃ h : Polynomial A, ∀ z, f (g.eval (algebraMap A T z) * t) = h.eval z := by
  induction g using Polynomial.induction_on' with
  | add _ _ h h' =>
    obtain ⟨a,e⟩ := h
    obtain ⟨b,e'⟩ := h'
    exact ⟨a+b, fun z => by rw [eval_add,add_mul,map_add,e,e',eval_add]⟩
  | monomial n c =>
    refine ⟨monomial n (f (c*t)), fun z => ?_⟩
    rw [eval_monomial, mul_comm c, ← map_pow, mul_assoc,
      ← Algebra.smul_def, map_smul, eval_monomial, smul_eq_mul, mul_comm]

variable {j : JAction B.geo q.J.h} {R : Reed O}
    (hj : Joins j) (r : Roll R j)
    (m : Marker K.G) {σ : K →+* Cp p} (w : Wing q σ)

include hj r

open Reed Vox

lemma sea_wired (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (g : Polynomial T) :
    Wired j (fun s =>
      ((g.eval (algebraMap A T (w.z s))) • R.sea K n (vane m (q.τ s * t))).run (mic p K)) := by
  simp_rw [run_act,sea,amp,run_finset_sup,run_pull]
  -- not eta-pattern for "Wired.sum"; give family explicitly
  let i (u : Seats K) (s) := (dial (choir p K) u).comp
    ((AddMonoidHom.mulLeft (g.eval (algebraMap A T (w.z s)))).comp (mic p K))
  refine Wired.sum hj _ (fun u s => (R.tone n (vane m (q.τ s * t))).run (i u s)) ?_
  intro u
  refine r w m n t ht _ (fun x => ?_)
  obtain ⟨h,e⟩ := poly ((choir p K).coord u) g (mic p K x)
  exact ⟨h, fun s => e _⟩

variable [BoxBranchAPI]

lemma wing_wired (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    Wired j (fun s => wingbox R m (w.x s) i (q.τ s * t)) := by
  have ep := mul_pos (Mesh.L_pos p) (Real.exp_pos m.left)
  obtain ⟨b,hb⟩ := exists_rat_gt (t / (Mesh.L p * Real.exp m.left))
  have bp := lt_of_le_of_lt (div_nonneg ht ep.le) hb
  obtain ⟨g,n,hg⟩ := w.partner i b
  convert sea_wired hj r m w t ht n g using 1
  ext1 s
  have shade : Shade .base p (vane m (q.τ s * t)) b := by
    refine ⟨by exact_mod_cast bp, fun _ =>
      Slots.energyLE_plate (mul_nonneg bp.le (Mesh.L_pos p).le) (fun _ h => h.1) ?_⟩
    rw [mul_assoc]
    exact (mul_le_of_le_one_left ht (q.scale.le_one s)).trans ((div_lt_iff₀ ep).mp hb).le
  exact congrArg (fun z => z.run (mic p K))
    ((R.well K (vane_strip p m _)).complement (R.back (vane_strip p m _).toFrame shade (hg s)))

lemma wingspan_wired (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Wired j (fun s => wingspan R m (w.x s) n (q.τ s * t)) := by
  refine Wired.sum hj (Finset.range n)
    (fun i s => wingbox R m (w.x s) (i+1) (q.τ s * t * (n-i : ℕ))) ?_
  intro i
  simp_rw [mul_assoc]
  exact wing_wired hj r m w _ (by positivity) _

variable [O.OK]
lemma wingspan_smooth (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Smooth j (fun s => wingspan R m (w.x s) n (q.τ s * t)) := by
  apply (wingspan_wired hj r m w n t ht).smooth hj
  convert Submodule.smul_mem q.J.h
    ((m.right - m.left) * ∑ i ∈ Finset.range n, t * (n-i:ℕ)) q.scale.mem using 1
  ext s
  have e := mul_nonneg (q.scale.nonneg s) ht
  rw [wingspan,(cascade R m (w.degree R s)).stair_len, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.sum_mul]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [max_eq_left (mul_nonneg e (Nat.cast_nonneg _))]
    ring
  · exact fun _ _ _ _ h =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le_sub_left h n)) e

/-- Roll produces the required smoothness at mobile markers and
the trial motion budget. -/
theorem smooth_flight (σ : K →+* Cp p) (ρ : Gp p → K.G)
    (hr : ∀ g x, σ (ρ g x) = g • σ x)
    (f : FrobeniusOK q) (h : Clear q K.G) (n : ℕ) (hn : 0 < n)
    (t u : ℝ) (ht : 0 < t) (hu : u = q.η * t)
    (term : 50 * t ≤ n * Real.exp (m.left - offT q) * q.contact)
    (center : 50 * u ≤ n * Real.exp (m.left - offC q) * q.contact) :
    Smooth j (flight (R.compose σ) q ρ m n t u) := by
  obtain ⟨w⟩ : Nonempty (Wing q (twistEmb σ m.label)) := inferInstance
  rw [funext (flap R m σ f h w ρ hr n hn t u ht hu term center)]
  exact wingspan_smooth hj r m w n _ (by positivity)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets

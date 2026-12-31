module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Horizon.Slope

/-!
# Small band arguments and slot coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- To prove a uniform eventual assertion, work along any family of examples
indexed by a horizon, even if the type of examples varies with T. -/
theorem Horizon.each {A : ℝ → Type} {p : ∀ T, A T → Prop}
    (h : ∀ {I} (s : Horizon I) (a : ∀ i, A (s.T i)), ∀ᶠ i in s.F, p (s.T i) (a i)) :
    ∀ᶠ T in atTop, ∀ a, p T a := by
  have hi : ∀ᶠ i : Sigma A in comap Sigma.fst atTop, p i.1 i.2 :=
    h (.on Sigma.fst) (fun i => i.2)
  exact (eventually_comap.mp hi).mono fun T h a => h ⟨T,a⟩ rfl

namespace Scene

open ArithmeticGeometry.Langlands

variable (x : Scene E K)

/-- Tuning of the Nib up to choice of pivot and row. -/
def nib (T : ℝ) (p : Pivot (Slot E x.P.k)) (i : Axis E) : Nib E x.P.k :=
  ⟨p,i,x.u T,x.d T⟩

variable {I : Type} (s : Horizon I)

theorem house_rate {q : I → FinPlace ℚ} {a}
    (h : s.Rate a (fun i => (q i).q)) :
    s.Up (x.α*a) (fun i => house (x.t (q i) : E)) :=
  ((h.rpow x.α).up.const_mul x.C).bound_nn
    (Eventually.of_forall fun _ => ⟨house_nonneg _, x.bound _⟩)

theorem coords_rate (m : ∀ i, Word K (x.a (s.T i))) (j : Axis E) :
    s.Up x.P.β (fun i => coords (x.c.τ (m i)) j) := by
  apply (((x.low_rate s).up.const_mul x.c.C).const_mul (axisFactor E)).bound
  exact Eventually.of_forall fun i => (coords_val _ _).trans
    (mul_le_mul_of_nonneg_left (x.c.house_τ _) (zero_le_one.trans factor_one))

private lemma stream_rate {f : I → ℝ} (h : s.Up 0 f)
    (m : ∀ i, Word K (x.a (s.T i))) :
    s.Up x.P.β (fun i => ‖stream x.c x.P.k (f i) (m i)‖) := by
  have entry (l : Slot E x.P.k) : s.Up x.P.β (fun i => stream x.c x.P.k (f i) (m i) l) := by
    have h' := (h.pow l.1.val).mul (x.coords_rate s m l.2)
    rw [mul_zero, zero_add] at h'
    exact h'
  intro b hb
  filter_upwards [eventually_all.mpr (fun l => entry l b hb)] with i hi
  rw [abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (exp_pos _).le]
  exact hi

open scoped Classical

private structure Scale (T : ℝ) where
  z : ℝ
  small : z ∈ band x.P.η T
  p : Pivot (Slot E x.P.k)
  m : Word K (x.a T)

private def amount (T) (c : x.Scale T) :=
  ‖c.p.write (stream x.c x.P.k (x.W T c.z) c.m)‖

private theorem capacity :
    ∀ᶠ T in atTop, ∀ c : x.Scale T, 2 * (x.amount T c + 1) < x.N T := by
  apply Horizon.each
  intro I s c
  have h : s.Up x.P.β (fun i => x.amount (s.T i) (c i)) := by
    have h₁ : s.Up 0 (fun i => x.W (s.T i) (c i).z) := x.W_rate (fun i => (c i).small)
    have h₂ := x.stream_rate s h₁ (fun i => (c i).m)
    exact (h₂.const_mul (1+Fintype.card (Slot E x.P.k))).bound_nn
      (Eventually.of_forall fun i => ⟨norm_nonneg _, (c i).p.norm_write _⟩)
  exact (((h.add ((s.const 1).relax x.P.β_pos.le)).const_mul 2).lt
    (x.modulus_rate s) (lt_add_of_pos_right _ x.P.δ_pos)).mono fun i hi =>
    (le_abs_self _).trans_lt hi

theorem space :
    ∀ᶠ T in atTop, ∀ p : Pivot (Slot E x.P.k), ∀ z ∈ band x.P.η T,
      ∀ m : Word K (x.a T),
      2 * (‖p.write (stream x.c x.P.k (x.W T z) m)‖ + 1) < x.N T :=
  x.capacity.mono fun _ h p z hz m => h ⟨z,hz,p,m⟩

/-- Exact width bound on shore. -/
theorem tiny {T w} (h : w ∈ shore x.P.η T) : |exp w * x.d T| ≤ 1 := by
  rw [d, ← exp_add, abs_of_pos (exp_pos _), exp_le_one_iff, ← sub_eq_add_neg]
  exact sub_nonpos.mpr h.2

theorem shore_pace (w : I → ℝ) (hw : ∀ i, w i ∈ shore x.P.η (s.T i)) :
    s.Pace x.P.η w := by
  have h : s.Pace x.P.η (fun i => x.P.η * s.T i) := s.slope _
  have e : s.Pace 0 (fun i => s.T i ^ (0.7:ℝ)) := s.sublinear (by norm_num)
  have lo := (h.sub e).tends
  have hi := (((s.flat 1).add h).add e).tends
  rw [sub_zero] at lo
  rw [add_zero, zero_add] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    ((s.large 0).mono fun i hp => div_le_div_of_nonneg_right (hw i).1 hp.le)
    ((s.large 0).mono fun i hp => div_le_div_of_nonneg_right (hw i).2 hp.le)

theorem place_pos (q : FinPlace ℚ) : (0 : ℝ) < q.q := by exact_mod_cast q.q_pos

theorem super_one (T : ℝ) : exp (-(T^2)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg T))

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

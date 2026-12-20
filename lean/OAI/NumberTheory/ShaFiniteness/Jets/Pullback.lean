module

public import OAI.NumberTheory.ShaFiniteness.Jets.Vanishing

/-!
# Unramified pullbacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits.EC Filter Topology

variable {E : Geo}

/-- Criterion for building a ring endomorphism. -/
lemma exists_induced {A : Pt → Pt} (hA : Tendsto A cofinite cofinite) (s : ℂ ≃+* ℂ)
    (h : ∀ f : FF E, ∃ g : FF E, ∀ᶠ P in cofinite, g.eval P = s (f.eval (A P))) :
    ∃ L : FF E →+* FF E,
      (∀ c, L (constant c) = constant (s c)) ∧
      (∀ f, ∀ᶠ P in cofinite, (L f).eval P = s (f.eval (A P))) := by
  choose g hg using h
  have hc (c) : g (constant c) = constant (s c) := by
    apply ext
    filter_upwards [hg (constant c)] with P hp
    rw [hp, eval_constant, eval_constant]
  let L : FF E →+* FF E :=
    { toFun := g
      map_zero' := by simpa using hc 0
      map_one' := by simpa using hc 1
      map_add' := by
        intro u v
        apply ext
        filter_upwards [hg (u+v), hg u, hg v, (g u).generic_reg, (g v).generic_reg,
          hA.eventually u.generic_reg, hA.eventually v.generic_reg] with P he hu hv h1 h2 h3 h4
        rw [eval_add h1 h2, he, hu, hv, eval_add h3 h4, map_add]
      map_mul' := by
        intro u v
        apply ext
        filter_upwards [hg (u*v), hg u, hg v, (g u).generic_reg, (g v).generic_reg,
          hA.eventually u.generic_reg, hA.eventually v.generic_reg] with P he hu hv h1 h2 h3 h4
        rw [eval_mul h1 h2, he, hu, hv, eval_mul h3 h4, map_mul] }
  exact ⟨L,hc,hg⟩

section Affine
variable {n : ℤ}

lemma tendsto_aff (hn : n ≠ 0) (P : Pt) :
    Tendsto (fun Q : Pt => n • Q + P) cofinite cofinite := by
  rw [Tendsto, le_cofinite_iff_eventually_ne]
  intro R
  rw [eventually_map]
  let : NeZero n.natAbs := ⟨by simpa⟩
  by_cases h : ∃ Q, n • Q + P = R
  · obtain ⟨Q,rfl⟩ := h
    rw [eventually_cofinite]
    refine (Set.finite_range (fun g : Grid n.natAbs => g.val + Q)).subset ?_
    intro R hR
    have : n • (R-Q) = 0 := by
      rw [smul_sub]; exact sub_eq_zero.mpr (add_right_cancel (not_not.mp hR))
    refine ⟨⟨R-Q, mem_grid.mpr ?_⟩, sub_add_cancel ..⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
    rcases abs_choice n with e|e <;> simp [e,this]
  push Not at h
  exact Eventually.of_forall h

lemma exists_aff (E : Geo) (hn : n ≠ 0) (P) :
    ∃ L : FF E →ₐ[ℂ] FF E, ∀ f, ∀ᶠ Q in cofinite, (L f).eval Q = f.eval (n • Q + P) := by
  obtain ⟨L,hc,h⟩ := exists_induced (E := E) (tendsto_aff hn P) (RingEquiv.refl _) (by
    intro f
    obtain ⟨s,hs,u,hu,h⟩ := f.rep_exists
    let r := {Q | Q + P ∈ s}
    let t := {Q | n • Q + P ∈ s}
    have ht : t ∈ cofinite := tendsto_aff hn P hs
    have hv : E.T.Ell t (fun Q => u (n • Q + P)) :=
      (hu.translate P (s' := r) (fun _ h => h)).pull n (fun _ h => h)
    refine ⟨ofEll ht hv, ?_⟩
    filter_upwards [ht] with Q hQ
    exact (eval_ell ht hv (germ_ofEll ht hv) hQ).2.trans (eval_ell hs hu h hQ).2.symm)
  exact ⟨{ L with commutes' := hc }, h⟩

/-- Pullback by an affine map of the torus. -/
def aff (hn : n ≠ 0) (P : Pt) : FF E →ₐ[ℂ] FF E := (exists_aff E hn P).choose

lemma tendsto_zmul_punctured (hn : n ≠ 0) :
    Tendsto (fun t : ℂ => n * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have : Tendsto (fun t : ℂ => n * t) (𝓝 0) (𝓝 0) := by
    simpa [id] using! (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul (n : ℂ)
  exact this.inf (tendsto_principal_principal.mpr fun _ h => mul_ne_zero (by exact_mod_cast hn) h)

lemma trace_aff (hn : n ≠ 0) (P Q) (f : FF E) :
    (aff hn P f).trace Q =ᶠ[𝓝[≠] 0] (f.trace (n • Q + P) ∘ fun t => n * t) := by
  have h : ∀ᶠ R in cofinite, (aff hn P f).eval R = f.eval (n • R + P) :=
    (exists_aff E hn P).choose_spec f
  apply (trace_congr (germ_eval _) _).trans
  apply EventuallyEq.trans _
    ((trace_congr (germ_eval _) _).symm.comp_tendsto (tendsto_zmul_punctured hn))
  filter_upwards [(inc_generic E Q).eventually h] with t ht
  rw [ht, Function.comp_apply, inc, inc, ← zsmul_eq_mul, map_zsmul, map_zsmul,
    smul_add, add_right_comm]

lemma ord_aff (hn : n ≠ 0) (P Q) (f : FF E) :
    (aff hn P f).ord Q = f.ord (n • Q + P) := by
  rw [ord, meromorphicOrderAt_congr (trace_aff ..),
    meromorphicOrderAt_comp_of_deriv_ne_zero, mul_zero]
  · rfl
  · exact analyticAt_const.mul analyticAt_id
  · simpa using (show (n : ℂ) ≠ 0 from by exact_mod_cast hn)

lemma eval_aff (hn : n ≠ 0) (P Q) (f : FF E) :
    (aff hn P f).eval Q = f.eval (n • Q + P) := by
  by_cases h : f.Reg (n • Q + P)
  · exact (of_limit ((h.limit.comp (tendsto_zmul_punctured hn)).congr'
      (trace_aff ..).symm)).2
  have : ¬ (aff hn P f).Reg Q := by rwa [Reg, Van, ord_aff]
  rw [eval_pole h, eval_pole this]

end Affine

/-- Translation in the argument. -/
def shift (P : Pt) : FF E →ₐ[ℂ] FF E := aff (n := 1) one_ne_zero P

/-- Reflection about zero in the argument. -/
def reflect : FF E →ₐ[ℂ] FF E := aff (n := -1) (by decide) 0

/-- Pullback by multiplication. -/
def pull (d : ℕ) [NeZero d] : FF E →ₐ[ℂ] FF E :=
  aff (n := d) (by exact_mod_cast NeZero.ne d) 0

@[simp] lemma eval_shift (P) (Q) (f : FF E) : (shift P f).eval Q = f.eval (Q+P) := by
  simp [shift, eval_aff]

@[simp] lemma van_shift (P) (Q m) (f : FF E) : (shift P f).Van Q m ↔ f.Van (Q+P) m := by
  simp [Van, shift, ord_aff]

@[simp] lemma reg_shift (P) (Q) (f : FF E) : (shift P f).Reg Q ↔ f.Reg (Q+P) :=
  van_shift ..

@[simp] lemma jump_shift (P) (Q m) (f : FF E) : (shift P f).Jump Q m ↔ f.Jump (Q+P) m := by
  simp [Jump, shift, ord_aff]

@[simp] lemma eval_reflect (Q) (f : FF E) : (reflect f).eval Q = f.eval (-Q) := by
  simp [reflect, eval_aff]

@[simp] lemma van_reflect (Q m) (f : FF E) : (reflect f).Van Q m ↔ f.Van (-Q) m := by
  simp [Van, reflect, ord_aff]

@[simp] lemma reg_reflect (Q) (f : FF E) : (reflect f).Reg Q ↔ f.Reg (-Q) :=
  van_reflect ..

@[simp] lemma jump_reflect (Q m) (f : FF E) : (reflect f).Jump Q m ↔ f.Jump (-Q) m := by
  simp [Jump, reflect, ord_aff]

@[simp] lemma eval_pull (d : ℕ) [NeZero d] (Q) (f : FF E) : (pull d f).eval Q = f.eval (d • Q) := by
  simp [pull, eval_aff]

@[simp] lemma van_pull (d : ℕ) [NeZero d] (Q m) (f : FF E) : (pull d f).Van Q m ↔ f.Van (d • Q) m := by
  simp [Van, pull, ord_aff]

@[simp] lemma reg_pull (d : ℕ) [NeZero d] (Q) (f : FF E) : (pull d f).Reg Q ↔ f.Reg (d • Q) :=
  van_pull ..

@[simp] lemma jump_pull (d : ℕ) [NeZero d] (Q m) (f : FF E) : (pull d f).Jump Q m ↔ f.Jump (d • Q) m := by
  simp [Jump, pull, ord_aff]

@[simp] lemma map_constant (L : FF E →ₐ[ℂ] FF E) (c : ℂ) : L (constant c) = constant c :=
  L.commutes c

lemma ext_eval {f g : FF E} (h : ∀ P, f.eval P = g.eval P) : f = g :=
  ext (Eventually.of_forall h)

@[simp] lemma shift_zero (f : FF E) : shift 0 f = f := by
  apply ext_eval; simp

lemma shift_shift (P Q) (f : FF E) : shift P (shift Q f) = shift (P+Q) f := by
  apply ext_eval; simp [add_assoc]

@[simp] lemma reflect_reflect (f : FF E) : reflect (reflect f) = f := by
  apply ext_eval; simp

lemma reflect_shift (P) (f : FF E) : reflect (shift P f) = shift (-P) (reflect f) := by
  apply ext_eval; simp [add_comm]

lemma shift_pull (d : ℕ) [NeZero d] (P) (f : FF E) :
    shift P (pull d f) = pull d (shift (d • P) f) := by
  apply ext_eval; simp [smul_add]

lemma tendsto_mul (d : ℕ) [NeZero d] :
    Tendsto (fun P : Pt => d • P) cofinite cofinite := by
  simpa using tendsto_aff (n := d) (by exact_mod_cast NeZero.ne d) 0

end OAI.NumberTheory.ShaFiniteness.Jets.FF

module

public import OAI.NumberTheory.ShaFiniteness.Jets.XY

/-!
# Transport by field automorphisms

Using local generation by coordinates avoids any continuity assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits.EC Filter

variable {E : Geo} {f g : FF E} {P : Pt} (s : ℂ ≃+* ℂ)

lemma transport_exists (hf : f.Reg P) :
    ∃ g : FF E, (∀ᶠ Q in cofinite, g.eval (E.auto s Q) = s (f.eval Q)) ∧
      g.Reg (E.auto s P) ∧ g.eval (E.auto s P) = s (f.eval P) := by
  obtain ⟨a,ha⟩ : ∃ a, P + a ≠ 0 := by
    obtain ⟨a,ha⟩ := exists_ne (-P)
    exact ⟨a, by rwa [add_comm, Ne, ← eq_neg_iff_add_eq_zero]⟩
  let L := cofinite ⊔ pure P
  let S := fun f : FF E => ∃ g : FF E, ∀ᶠ Q in L,
    f.Reg Q ∧ g.Reg (E.auto s Q) ∧ g.eval (E.auto s Q) = s (f.eval Q)
  suffices S f by
    obtain ⟨g,h⟩ := this
    rw [show L = cofinite ⊔ pure P from rfl, eventually_sup, eventually_pure] at h
    exact ⟨g, h.1.mono fun _ h => h.2.2, h.2.2⟩
  have hh : ∀ᶠ Q in L, Q + a ≠ 0 := eventually_sup.mpr ⟨by
    simp [← eq_neg_iff_add_eq_zero], eventually_pure.mpr ha⟩
  refine gen_regular (S := S) ?_ ?_ ?_ ?_ ?_ ha ?_ hf
  · intro c
    exact ⟨constant (s c), .of_forall fun Q => ⟨reg_constant .., reg_constant .., by simp⟩⟩
  · refine ⟨shift (E.auto s a) (x E), ?_⟩
    filter_upwards [hh] with Q hQ
    rw [reg_shift, reg_shift, eval_shift, eval_shift, ← map_add]
    exact ⟨reg_x hQ, reg_x (by simpa [-map_add]), by simp [-map_add, E.auto_x]⟩
  · refine ⟨shift (E.auto s a) (y E), ?_⟩
    filter_upwards [hh] with Q hQ
    rw [reg_shift, reg_shift, eval_shift, eval_shift, ← map_add]
    exact ⟨reg_y hQ, reg_y (by simpa [-map_add]), by simp [-map_add, E.auto_y]⟩
  · rintro f g ⟨f',hf⟩ ⟨g',hg⟩
    refine ⟨f'+g', ?_⟩
    filter_upwards [hf,hg] with Q h k
    exact ⟨h.1.add k.1, h.2.1.add k.2.1,
      by rw [eval_add h.1 k.1, eval_add h.2.1 k.2.1, h.2.2, k.2.2, map_add]⟩
  · rintro f g ⟨f',hf⟩ ⟨g',hg⟩
    refine ⟨f'*g', ?_⟩
    filter_upwards [hf,hg] with Q h k
    exact ⟨h.1.times k.1, h.2.1.times k.2.1,
      by rw [eval_mul h.1 k.1, eval_mul h.2.1 k.2.1, h.2.2, k.2.2, map_mul]⟩
  · rintro f g ⟨f',hf⟩ ⟨g',hg⟩ hj
    refine ⟨f'/g', ?_⟩
    have ne : ∀ᶠ Q in L, g.eval Q ≠ 0 :=
      eventually_sup.mpr ⟨generic_ne hj.ne, eventually_pure.mpr hj.eval_ne⟩
    filter_upwards [hf,hg,ne] with Q h k n
    have j := jump_zero_iff.mpr n
    have j' : g'.Jump (E.auto s Q) 0 := jump_zero_iff.mpr (by simpa [k.2.2])
    exact ⟨h.1.over j, h.2.1.over j',
      by rw [eval_div h.1 j, eval_div h.2.1 j', h.2.2, k.2.2, map_div₀]⟩

lemma exists_conj (E : Geo) :
    ∃ L : FF E →+* FF E,
      (∀ c, L (constant c) = constant (s c)) ∧
      (∀ f, ∀ᶠ P in cofinite, (L f).eval P = s (f.eval ((E.auto s).symm P))) := by
  have ht := (E.auto s).symm.injective.tendsto_cofinite
  apply exists_induced ht
  intro f
  obtain ⟨P,hP⟩ := f.generic_reg.exists
  obtain ⟨g,h,-⟩ := transport_exists s hP
  exact ⟨g, (ht.eventually h).mono fun Q hQ => by simpa using hQ⟩

/-- Transport functions along an automorphism of the recomputed coordinates. -/
def galois : FF E →+* FF E := (exists_conj s E).choose

@[simp] lemma galois_constant (c) :
    galois s (constant (E := E) c) = constant (s c) :=
  (exists_conj s E).choose_spec.1 c

lemma galois_spec (f : FF E) :
    ∀ᶠ P in cofinite, (galois s f).eval P = s (f.eval ((E.auto s).symm P)) :=
  (exists_conj s E).choose_spec.2 f

lemma galois_eq (h : ∀ᶠ P in cofinite, g.eval (E.auto s P) = s (f.eval P)) :
    galois s f = g := by
  apply ext
  filter_upwards [galois_spec s f, (E.auto s).symm.injective.tendsto_cofinite.eventually h] with P h k
  rw [h, ← k, AddEquiv.apply_symm_apply]

lemma galois_local (hf : f.Reg P) :
    (galois s f).Reg (E.auto s P) ∧ (galois s f).eval (E.auto s P) = s (f.eval P) := by
  obtain ⟨g,h,hg⟩ := transport_exists s hf
  rwa [galois_eq s h]

@[simp] lemma galois_smul (c : ℂ) (f : FF E) :
    galois s (c • f) = s c • galois s f := by simp [smul_def]

@[simp] lemma eval_galois (f : FF E) (P) :
    (galois s f).eval (E.auto s P) = s (f.eval P) := by
  by_cases h : f.Reg P
  · exact (galois_local s h).2
  have : f⁻¹.Reg P := by
    obtain ⟨n,hn⟩ := jump_exists (f := f) (by rintro rfl; exact h (reg_zero _)) P
    have := mt hn.van_iff.mpr h
    exact hn.inv.van.reg (by omega)
  simpa using (galois_local s this).2

@[simp] lemma galois_x : galois s (x E) = x E := by
  apply galois_eq
  simp [E.auto_x]

@[simp] lemma galois_y : galois s (y E) = y E := by
  apply galois_eq
  simp [E.auto_y]

lemma galois_shift (f : FF E) (P) :
    galois s (shift P f) = shift (E.auto s P) (galois s f) := by
  apply galois_eq
  exact .of_forall fun Q => by rw [eval_shift, eval_shift, ← map_add, eval_galois]

lemma galois_pull (f : FF E) (d : ℕ) [NeZero d] :
    galois s (pull d f) = pull d (galois s f) := by
  apply galois_eq
  exact .of_forall fun Q => by rw [eval_pull, eval_pull, ← map_nsmul, eval_galois]

@[simp] lemma galois_u : galois s (u E) = u E := by simp [u]

@[simp] lemma galois_param (P) :
    galois s (param E P) = param E (E.auto s P) := by simp [param, galois_shift]

lemma jump_eval_div_iff (f : FF E) (P) (n : ℤ) :
    f.Jump P n ↔ (f / param E P ^ n).eval P ≠ 0 := by
  rw [← jump_zero_iff]
  have h : (param E P ^ n).Jump P n :=
    ((jump_param E P).zpow n).congr (mul_one _)
  constructor
  · exact fun k => (k.div h).congr (sub_self _)
  · intro k
    rw [← div_mul_cancel₀ f h.ne]
    exact (k.mul h).congr (zero_add _)

@[simp] lemma jump_galois (P n) (f : FF E) :
    (galois s f).Jump (E.auto s P) n ↔ f.Jump P n := by
  rw [jump_eval_div_iff, jump_eval_div_iff, ← galois_param,
    ← map_zpow₀, ← map_div₀, eval_galois]
  simp

@[simp] lemma van_galois (P n) (f : FF E) :
    (galois s f).Van (E.auto s P) n ↔ f.Van P n := by
  by_cases h : f = 0
  · simp [h]
  obtain ⟨m,hj⟩ := jump_exists h P
  rw [((jump_galois s P m f).mpr hj).van_iff, hj.van_iff]

@[simp] lemma reg_galois (P) (f : FF E) :
    (galois s f).Reg (E.auto s P) ↔ f.Reg P := van_galois ..

end OAI.NumberTheory.ShaFiniteness.Jets.FF

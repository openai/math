module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Packet
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-!
# Plane API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix

variable {ι : Type}
variable {V : Submodule ℂ (ι → ℂ)} {b b' : Matrix ι (Fin 2) ℂ}

abbrev G2 := GL (Fin 2) ℂ

namespace PlaneBasis

lemma change (h : PlaneBasis V b) (h' : PlaneBasis V b') : ∃ g : G2, b * g.val = b' :=
  exists_gl_of_range_eq h.inj h'.inj (h.range.trans h'.range.symm)

lemma col_mem (h : PlaneBasis V b) (j : Fin 2) : b.col j ∈ V :=
  h.range ▸ mat_col_mem_range b j

end PlaneBasis

variable [DecidableEq ι] [Fintype ι]

/-- Coordinates of a plane action. Totalized outside the intended inputs. -/
def coord (b : Matrix ι (Fin 2) ℂ) (g : GL ι ℂ) : G2 :=
  Classical.epsilon fun r => g.val * b = b * r.val

namespace PlaneBasis

variable {g g' : GL ι ℂ}

/-- Characterizing property of `coord`. -/
lemma comm (h : PlaneBasis V b) (hg : MatStable g.val V) :
    g.val * b = b * (coord b g).val := by
  rw [← h.range] at hg
  obtain ⟨r, hr⟩ := hg.lift_gl h.inj
  exact Classical.epsilon_spec (p := fun r : G2 => g.val * b = b * r.val) ⟨r, hr.symm⟩

lemma coord_eq (h : PlaneBasis V b) {r : G2} (e : g.val * b = b * r.val) :
    coord b g = r := by
  have hs : MatStable g.val V :=
    h.range ▸ matStable_range e.symm
  exact Units.ext (mat_cancel_left h.inj ((h.comm hs).symm.trans e))

lemma coord_one (h : PlaneBasis V b) : coord b (1 : GL ι ℂ) = 1 :=
  h.coord_eq (by simp)

lemma coord_mul (h : PlaneBasis V b) (hg : MatStable g.val V) (hg' : MatStable g'.val V) :
    coord b (g * g') = coord b g * coord b g' :=
  h.coord_eq (msq_mul (h.comm hg).symm (h.comm hg').symm).symm

lemma coord_inv (h : PlaneBasis V b) (hg : MatStable g.val V) :
    coord b g⁻¹ = (coord b g)⁻¹ :=
  h.coord_eq (msq_inv (h.comm hg).symm).symm

/-- Action coordinates as a group homomorphism on any group acting
stably. -/
def coordHom (h : PlaneBasis V b) {G : Type*} [Monoid G] (ρ : G →* GL ι ℂ)
    (hρ : ∀ g, MatStable (ρ g).val V) : G →* G2 where
  toFun g := coord b (ρ g)
  map_one' := by rw [map_one, h.coord_one]
  map_mul' g g' := by rw [map_mul]; exact h.coord_mul (hρ _) (hρ _)

lemma onPlane (h : PlaneBasis V b) (hg : MatStable g.val V) (t d : ℂ) :
    OnPlane V g t d ↔ (coord b g).val.trace = t ∧ (coord b g).val.det = d := by
  refine ⟨fun H => H b h _ (h.comm hg), ?_⟩
  intro htd b' h' r e
  obtain ⟨u, rfl⟩ := h.change h'
  have hr :
      (coord b g).val * u.val = u.val * r.val := by
    apply mat_cancel_left h.inj
    rw [← Matrix.mul_assoc, ← h.comm hg, Matrix.mul_assoc, e, Matrix.mul_assoc]
  rw [← gl_inv_mul_eq.mpr hr]
  rw [trace_mul_comm, gl_mul_inv_cancel_right, det_mul, det_mul]
  rw [mul_left_comm, ← det_mul (u⁻¹).val u.val, Units.inv_mul, det_one, mul_one]
  exact htd

omit [DecidableEq ι] [Fintype ι] in
lemma finrank (h : PlaneBasis V b) : Module.finrank ℂ V = 2 := by
  rw [← h.range, LinearMap.finrank_range_of_inj h.inj]
  simp

lemma map (h : PlaneBasis V b) (x : GL ι ℂ) :
    PlaneBasis (glSub x V) (x.val * b) :=
  ⟨minj_mul (minj_gl x) h.inj, by rw [mat_range_mul, h.range]; rfl⟩

omit [DecidableEq ι] [Fintype ι] in
lemma twists (h : PlaneBasis V b) (σ : GalC) :
    PlaneBasis (twistSub σ V) (twist σ b) :=
  ⟨by rw [← mat_ker_eq_bot, ← twistSub_ker,
      (mat_ker_eq_bot b).mpr h.inj, map_bot],
    by rw [← twistSub_range, h.range]⟩

lemma coord_twist (h : PlaneBasis V b) (hg : MatStable g.val V) (σ : GalC) :
    coord (twist σ b) (twist σ g) = twist σ (coord b g) := by
  apply (h.twists σ).coord_eq
  change twist σ g.val * _ = _ * twist σ (coord b g).val
  rw [← twist_matrix_mul, h.comm hg, twist_matrix_mul]

omit [DecidableEq ι] in
lemma rational (h : PlaneBasis V b) {K : Type} [Field K] [Algebra K ℂ]
    (hr : DefinedOver K (V : Set (ι → ℂ))) :
    ∃ b', PlaneBasis V b' ∧ IsRationalPoint K b' := by
  obtain ⟨b', r, i, e⟩ := hr.exists_minj_range (m := Fin 2) (by rw [h.finrank, Fintype.card_fin])
  exact ⟨b', ⟨i, e⟩, r⟩

lemma exists_period (h : PlaneBasis V b) (P : GL ι ℂ)
    (hr : DefinedOver qbar (V : Set (ι → ℂ)))
    (hd : DefinedOver qbar (glSub P V : Set (ι → ℂ))) :
    ∃ p, PeriodFor P V p := by
  obtain ⟨b', b'b, b'r⟩ := h.rational hr
  obtain ⟨d, db, dr⟩ := (b'b.map P).rational hd
  obtain ⟨p,e⟩ := db.change (b'b.map P)
  exact ⟨p, b', d, b'r, dr, b'b, e.symm⟩

end PlaneBasis

namespace Packet

variable {X : Sys ⊥ ι} {n M : ℕ} (A : Packet X n M) (f : Newform n)

include A in
lemma c_sq : X.jump kappa * X.jump kappa = 1 := by
  nth_rw 2 [← A.rat kappa (.rat _)]
  unfold RSys.jump
  have e : kappa.trans kappa = .refl ℂ :=
    DFunLike.ext _ _ fun x => starRingEnd_self_apply x
  rw [twist_mul, twist_inv, mul_assoc, mul_inv_cancel_left, ← twist_trans, e, twist_refl,
    inv_mul_cancel]

lemma c_hol : (X.jump kappa).val *ᵥ A.hol f = A.anti f := rfl

lemma c_anti : (X.jump kappa).val *ᵥ A.anti f = A.hol f := by
  rw [anti, mulVec_mulVec, ← Units.val_mul, A.c_sq, Units.val_one, one_mulVec]

lemma hol_mem : A.hol f ∈ A.plane f :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma anti_mem : A.anti f ∈ A.plane f :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

lemma pair_mulVec (v : Fin 2 → ℂ) :
    A.pair f *ᵥ v = v 0 • A.hol f + v 1 • A.anti f := by
  ext
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (mul_comm ..) (mul_comm ..)

lemma pair_range : (A.pair f).mulVecLin.range = A.plane f := by
  refine le_antisymm ((mat_range_le _).mpr ?_) (Submodule.span_le.mpr ?_)
  · intro j
    fin_cases j
    · exact A.hol_mem f
    · exact A.anti_mem f
  · rintro v (rfl | h)
    · exact mat_col_mem_range (A.pair f) 0
    · rcases Set.mem_singleton_iff.mp h with rfl
      exact mat_col_mem_range (A.pair f) 1

lemma c_stable : MatStable (X.jump kappa).val (A.plane f) := by
  rw [plane_def, matStable_span_iff]
  rintro v (rfl | h)
  · exact A.anti_mem f
  · rw [Set.mem_singleton_iff] at h
    rw [h, A.c_anti]
    exact A.hol_mem f

variable (hf : f.level ∣ M)
include hf

lemma conj_hol : twist kappa (A.hol f) = A.anti f.bar :=
  minj_gl (X.jump kappa) <|
    (A.jump f hf kappa).trans (A.c_anti f.bar).symm

lemma conj_anti : twist kappa (A.anti f) = A.hol f.bar := by
  rw [anti, twist_matrix_mulVec, A.rat.gl_val kappa (.rat _), A.conj_hol f hf, A.c_anti]

lemma anti_ne_zero : A.anti f ≠ 0 := by
  intro he
  apply A.ne_zero f hf
  rw [← A.c_anti, he, mulVec_zero]

lemma hod_anti (t : HT) :
    (X.T (.hod t)).val *ᵥ A.anti f = (t.2.val ^ (n + 1)) • A.anti f :=
  A.hod' f hf t

lemma pair_basis : PlaneBasis (A.plane f) (A.pair f) := by
  refine ⟨?_, A.pair_range f⟩
  rw [← mat_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change A.pair f *ᵥ v = 0 at hv
  rw [A.pair_mulVec] at hv
  let t : HT := (Units.mk0 2 (by norm_num), 1)
  have e := congrArg (fun x => (X.T (.hod t)).val *ᵥ x) hv
  rw [mulVec_add, mulVec_smul, mulVec_smul, A.hod f hf, A.hod_anti f hf, mulVec_zero] at e
  rw [show t.2.val = 1 from rfl, one_pow, one_smul, smul_smul] at e
  have e' := add_right_cancel (e.trans hv.symm)
  have l : t.1.val ^ (n+1) ≠ 1 := by
    change (2 : ℂ) ^ (n+1) ≠ 1
    exact_mod_cast (one_lt_pow₀ (show 1 < (2 : ℕ) from by decide) (Nat.succ_ne_zero n)).ne'
  have v0 : v 0 = 0 := by
    by_contra h
    exact l (mul_left_cancel₀ h <|
      (smul_left_injective ℂ (A.ne_zero f hf) e').trans (mul_one _).symm)
  rw [v0, zero_smul, zero_add] at hv
  funext j
  fin_cases j
  · exact v0
  · exact (smul_eq_zero.mp hv).resolve_right (A.anti_ne_zero f hf)

lemma hod_stable (t : HT) : MatStable (X.T (.hod t)).val (A.plane f) := by
  rw [plane_def, matStable_span_iff]
  rintro v (rfl | h)
  · rw [A.hod f hf]
    exact (A.plane f).smul_mem _ (A.hol_mem f)
  · rw [Set.mem_singleton_iff] at h
    rw [h, A.hod_anti f hf]
    exact (A.plane f).smul_mem _ (A.anti_mem f)

lemma coord_hod (t : HT) :
    (coord (A.pair f) (X.T (.hod t))).val =
      diagonal ![t.1.val ^ (n + 1), t.2.val ^ (n + 1)] := by
  apply mat_cancel_left (A.pair_basis f hf).inj
  rw [← (A.pair_basis f hf).comm (A.hod_stable f hf t)]
  ext i j
  rw [mul_diagonal, mul_comm]
  fin_cases j
  · exact congrFun (A.hod f hf t) i
  · exact congrFun (A.hod_anti f hf t) i

lemma coord_c :
    (coord (A.pair f) (X.jump kappa)).val = !![0, 1; 1, 0] := by
  apply mat_cancel_left (A.pair_basis f hf).inj
  rw [← (A.pair_basis f hf).comm (A.c_stable f)]
  ext i j
  conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j <;> simp
  · exact congrFun (A.c_hol f) i
  · exact congrFun (A.c_anti f) i

variable [Theory]

lemma twist_plane (σ : GalC) :
    twistSub σ (A.plane f) = A.plane (f.gal (galCEqv σ)) := by
  have hg : (f.gal (galCEqv σ)).level ∣ M := by rwa [Theory.gal_level]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [A.plane_def, twistSub_span, Submodule.span_le]
    rintro _ ⟨v, rfl | h, rfl⟩
    · exact A.betti f hf σ
    · rw [Set.mem_singleton_iff] at h
      rw [h, anti, twist_matrix_mulVec, A.rat.gl_val σ (.rat _)]
      exact A.c_stable _ (A.betti f hf σ)
  · rw [((A.pair_basis f hf).twists σ).finrank, (A.pair_basis _ hg).finrank]

lemma defined_plane : DefinedOver qbar (A.plane f : Set (ι → ℂ)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [A.twist_plane f hf]
  congr 1
  apply Theory.a_injective
  ext k
  rw [Theory.gal_a]
  exact hσ ⟨_, Theory.algebraic _ _⟩

/-- For each jump j the plane jΠ_f contains hol. -/
lemma hol_mem_jump (σ : GalC) :
    A.hol f ∈ glSub (X.jump σ) (A.plane f) := by
  let g := f.gal (galCEqv σ)⁻¹
  have hg : g.level ∣ M := by simpa [g, Theory.gal_level] using hf
  have e : g.gal (galCEqv σ) = f := by rw [← f.gal_mul, mul_inv_cancel, f.gal_one]
  rw [← e, ← A.jump g hg σ, gl_mem_glSub]
  exact A.betti g hg σ

variable (hz : ∀ S : Submodule ℂ (ι → ℂ), ZClosed (glSubStabilizer S : Set (GL ι ℂ)))
include hz

lemma stable_mt {g} (hg : g ∈ X.mt RI.hod) : MatStable g.val (A.plane f) := by
  let H := ⨅ (f : Newform n) (_ : f.level ∣ M), glSubStabilizer (A.plane f)
  have mem {x} : x ∈ H ↔ ∀ f : Newform n, f.level ∣ M → MatStable x.val (A.plane f) := by
    simp only [H, Subgroup.mem_iInf, mem_glSubStabilizer]
  have hx : X.mt RI.hod ≤ H := by
    apply X.mt_minimal
    · unfold H
      simp_rw [Subgroup.coe_iInf]
      let := zariski (GL ι ℂ)
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => hz _
    · intro σ _ x hx
      apply mem.mpr
      intro f hf
      let f' := f.gal (galCEqv σ)⁻¹
      have hl : f'.level ∣ M := by simpa [f', Theory.gal_level] using hf
      have h : twistSub σ (A.plane f') = A.plane f := by
        rw [A.twist_plane _ hl, ← f.gal_mul, mul_inv_cancel, f.gal_one]
      rw [← h]
      exact (mem.mp hx f' hl).twist σ
    · exact fun t => mem.mpr fun f hf => A.hod_stable f hf t
  exact mem.mp (hx hg) _ hf

lemma stable_jump_of_conj (σ : GalC)
    (he : (X.jump σ)⁻¹ * twist kappa (X.jump σ) ∈ X.mt RI.hod) :
    MatStable (X.jump σ).val (A.plane f) := by
  rw [matStable_iff_glSub]
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_glSub ..).symm
  apply Submodule.span_le.mpr
  rintro v (rfl | h)
  · exact A.hol_mem_jump f hf σ
  -- Conjugate, using rationality of the component containing the jump.
  rw [Set.mem_singleton_iff] at h
  subst v
  have hl : f.bar.level ∣ M := by rwa [f.bar_level]
  have hv := (twist_mem_twistSub kappa _).mpr (A.hol_mem_jump _ hl σ)
  rw [A.conj_hol _ hl, f.bar_bar, twistSub_glSub, A.twist_plane _ hl,
    show f.bar.gal (galCEqv kappa) = f from f.bar_bar] at hv
  rw [← mul_inv_cancel_left (X.jump σ) (twist kappa (X.jump σ)), glSub_mul,
    (A.stable_mt f hf hz he).glSub_eq] at hv
  exact hv

lemma stable_jump (hX : X.Comparison) (σ : GalC) :
    MatStable (X.jump σ).val (A.plane f) := by
  apply A.stable_jump_of_conj f hf hz
  rw [hX.mt_eq]
  exact hX.twists (X.jump_mem_group (.bot σ)) kappa

omit hf in
/-- A packet has arithmetic group-stable planes and full period matrices as
soon as the comparison theorem applies to the ambient system.

`hz` (Zariski closedness of stabilizers) and `hs` (extendability of
automorphisms of the algebraic numbers) are stand-ins to limit dependencies. -/
lemma full_of_comparison (hs : Function.Surjective resBot) (hX : X.Comparison) :
    A.Full where
  stable f hf := by
    have h : X.group ≤ glSubStabilizer (A.plane f) := by
      let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
      rw [← hX.etGroup_eq ℓ]
      refine zSubgroupClosure_minimal ?_ (hz _)
      rintro _ ⟨s, rfl⟩
      obtain ⟨σ, rfl⟩ := hs s
      have hj := hX.jump_component ℓ (.bot σ)
      rw [← hX.mt_eq] at hj
      rw [← mul_inv_cancel_left (X.jump σ) (X.rho ℓ _)]
      exact mem_glSubStabilizer.mpr <|
        (A.stable_jump f hf hz hX σ).mul (A.stable_mt f hf hz hj)
    exact fun _ hg => mem_glSubStabilizer.mp (h hg)
  exists_period f hf := by
    refine (A.pair_basis f hf).exists_period X.P (A.defined_plane f hf) ?_
    rw [definedOver_iff_twistSub]
    intro σ hσ
    rw [twistSub_glSub, (A.defined_plane f hf).twistSub_eq hσ,
      show twist σ X.P = X.P * X.jump σ by rw [RSys.jump, mul_inv_cancel_left],
      glSub_mul, (A.stable_jump f hf hz hX σ).glSub_eq]

end Packet

/-- Availability of packet presentations for every newform. -/
def AllExpressed (geo : GeoPred) : Prop :=
  ∀ (n : ℕ) (f : Newform n), ∃ p, PacketExpression geo f p

end OAI.NumberTheory.Transcendence.MumfordTate.CForms

module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Trial

/-!
# Horizontal directions

For a hypothetical trial sequence we define a submodule W of the Betti lattice:
those vectors whose periods are always very nearly killed by the de Rham rows.
The rigidity argument will imply a certain invariance (`Stable`) of this lattice.
From it we derive

* W is exactly killed by all these rows in the tail (ultrafilter sense),
* the constant coordinate vanishes everywhere on W,
* the augmented lattice W' (adding the constant direction) has useful stability properties.

We need W at the good evaluation to get many separated planes;
we need W' at terminal evaluations to get few planes. The transition to W'
can be made after a local bridge: after p-adic splitting change of coordinates,
our row already very nearly kills W'. The stability of W' is what ensures that
on return to archimedean places we won't lose this gain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter Matrix Box
open Real (exp)

section Cast

variable {A B : Type}

/-- Cast an integral vector. -/
def ivec (R : Type) [CommRing R] : (B → ℤ) →+ (B → R) where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable (R : Type) [CommRing R]

lemma ivec_apply (v : B → ℤ) (i : B) : ivec R v i = v i := rfl

lemma ivec_int (v : B → ℤ) : ivec ℤ v = v := by ext; simp [ivec_apply]

lemma ivec_single [DecidableEq B] (i : B) (x : ℤ) :
    ivec R (Pi.single i x) = Pi.single i (x : R) := by
  ext j
  by_cases h : j = i <;> simp [ivec_apply, h]

lemma ivec_dot [Fintype B] (x y : B → ℤ) :
    ivec R x ⬝ᵥ ivec R y = (x ⬝ᵥ y : ℤ) := by
  simp [ivec_apply, dotProduct]

lemma ivec_mulVec [Fintype B] (M : Matrix A B ℤ) (x : B → ℤ) :
    ivec R (M *ᵥ x) = M.map (Int.castRingHom R) *ᵥ ivec R x :=
  funext ((Int.castRingHom R).map_mulVec M x)

variable {R} [Fintype B]

def Kills (W : Submodule ℤ (B → ℤ)) (f : B → R) : Prop :=
  ∀ x ∈ W, f ⬝ᵥ ivec R x = 0

lemma kills_ivec (W : Submodule ℤ (B → ℤ)) (f : B → ℤ)
    (h : ∀ x ∈ W, f ⬝ᵥ x = 0) : Kills W (ivec R f) :=
  fun x hx => by rw [ivec_dot, h x hx, Int.cast_zero]

end Cast

namespace Trial

/-- Our tail filter. -/
def tail : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance : tail.NeBot := by unfold tail; infer_instance

lemma tail_le : tail ≤ atTop := Ultrafilter.of_le atTop

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ}
variable (T : Trial p K d)

lemma tail_b : Tendsto T.b tail atTop := T.tendsto_b.mono_left tail_le

private lemma absorb (A C : ℝ) :
    ∀ᶠ m in tail, A * exp (-((C+1)*T.b m)) ≤ exp (-(C*T.b m)) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop A)] with m hm
  apply le_trans (mul_le_mul_of_nonneg_right (show A ≤ exp (T.b m) from hm) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_mul]
  exact le_of_eq (congrArg exp (by ring))

def horizontal : Submodule ℂ (Box d → ℂ) where
  carrier := {x | ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ x‖ ≤ exp (-(C*T.b m))}
  zero_mem' _ := Eventually.of_forall fun _ => by simpa using (Real.exp_pos _).le
  add_mem' {x y} hx hy C := by
    filter_upwards [hx (C+1), hy (C+1), T.absorb 2 C] with m hm hn hb
    rw [mulVec_add, dotProduct_add]
    exact (norm_add_le _ _).trans ((add_le_add hm hn).trans (by rwa [← two_mul]))
  smul_mem' c x hx C := by
    filter_upwards [hx (C+1), T.absorb ‖c‖ C] with m hm hb
    rw [mulVec_smul, dotProduct_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hb

/-- Horizontal lattice. -/
def W : Submodule ℤ (Box d → ℤ) :=
  Submodule.comap (ivec ℂ).toIntLinearMap (T.horizontal.restrictScalars ℤ)

lemma mem_W (x : Box d → ℤ) : x ∈ T.W ↔
    ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ ≤ exp (-(C*T.b m)) := Iff.rfl

lemma separation {x : Box d → ℤ} (hx : x ∉ T.W) :
    ∃ C, ∀ᶠ m in tail, exp (-(C*T.b m)) ≤ ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ := by
  rw [mem_W, not_forall] at hx
  obtain ⟨C, h⟩ := hx
  unfold tail at h
  exact ⟨C, (Ultrafilter.eventually_not.mpr h).mono fun m hm => (not_le.mp hm).le⟩

/-- Stability under a Zariski dense set. -/
def Stable : Prop :=
  ∃ s t : Set ℤ, s.Infinite ∧ t.Infinite ∧
    ∀ c ∈ s, ∀ a : I → ℤ, (∀ i, a i ∈ t) →
      ∀ x ∈ T.W, raw d c a *ᵥ x ∈ T.W

variable {T} {R : Type} [CommRing R] [IsDomain R] [CharZero R]

lemma Stable.kills_raw (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : R) (a : I → R) : Kills T.W (f ᵥ* raw d c a) := by
  obtain ⟨s, t, hs, ht, hw⟩ := h
  intro x hx
  rw [← dotProduct_mulVec]
  have hi : Function.Injective (Int.castRingHom R) := Int.cast_injective
  refine dot_raw_eq_zero (hs.image hi.injOn) (ht.image hi.injOn) ?_ c a
  rintro _ ⟨c, hc, rfl⟩ a ha
  choose b hb hb' using ha
  rw [← funext hb', ← map_raw, ← ivec_mulVec]
  exact hf _ (hw c hc b hb x hx)

lemma Stable.kills_mat (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : Rˣ) (a : I → R) : Kills T.W (f ᵥ* (rep d).mat c a) := by
  intro x hx
  rw [mat_eq, vecMul_smul, smul_dotProduct, h.kills_raw hf _ _ _ hx, smul_zero]

private lemma Stable.inverse_mem (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    (T.P⁻¹).val *ᵥ ivec ℂ x ∈ T.horizontal := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Box d)).surjective f
  have hv : Kills T.W v := fun y hy => (Submodule.mem_dualAnnihilator _).mp hf _ hy
  change v ⬝ᵥ _ = 0
  rw [dotProduct_mulVec, P, AffRep.period, AffRep.inv_gl, AffRep.val_gl]
  exact h.kills_mat hv _ _ _ hx

private lemma Stable.eventually_dot_eq_zero (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    ∀ᶠ m in tail, T.f m ⬝ᵥ x = 0 := by
  filter_upwards [h.inverse_mem hx 1, T.tail_b.eventually (eventually_gt_atTop 0)] with m hm hb
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, show T.row ℂ m = ivec ℂ (T.f m) by rfl,
    ivec_dot, one_mul, Complex.norm_intCast] at hm
  have hlt := hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  by_contra hn
  apply hlt.not_ge
  exact_mod_cast Int.one_le_abs hn

lemma Stable.eventually_kills (h : T.Stable) :
    ∀ᶠ m in tail, ∀ x ∈ T.W, T.f m ⬝ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := isNoetherian_def.mp inferInstance T.W
  have : ∀ᶠ m in tail, ∀ x : s, T.f m ⬝ᵥ x.val = 0 :=
    eventually_all.mpr fun x =>
      h.eventually_dot_eq_zero (hs ▸ Submodule.subset_span x.property)
  filter_upwards [this] with m hm
  rw [← hs]
  change Submodule.span ℤ _ ≤ LinearMap.ker (dotProductEquiv ℤ (Box d) (T.f m))
  exact Submodule.span_le.mpr fun x hx => hm ⟨x, hx⟩

lemma Stable.zero_coord (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) : x 0 = 0 := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  have hf : Kills T.W (T.f m) := fun y hy => by rw [ivec_int]; exact hm _ hy
  by_contra hn
  apply T.f_ne m
  apply eq_zero_of_pt
  intro a
  have := h.kills_raw hf 0 a x hx
  rw [ivec_int, ← dotProduct_mulVec, raw_const, dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hn

variable (T)

def zap : (Box d → ℤ) →ₗ[ℤ] (Box d → ℤ) :=
  LinearMap.id - (LinearMap.single ℤ (fun _ : Box d => ℤ) 0).comp (LinearMap.proj 0)

/-- W plus the constant direction (in the stable situation). -/
def W' : Submodule ℤ (Box d → ℤ) := T.W.comap zap

lemma mem_W' (x : Box d → ℤ) : x ∈ T.W' ↔ x - Pi.single 0 (x 0) ∈ T.W := Iff.rfl

lemma single_mem_W' (a : ℤ) : Pi.single 0 a ∈ T.W' := by simp [mem_W']

variable {T}

lemma Stable.W_le_W' (h : T.Stable) : T.W ≤ T.W' := by
  intro x hx
  simpa [mem_W', h.zero_coord hx] using hx

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_iff (h : T.Stable) (f : Box d → R) :
    Kills T.W' f ↔ Kills T.W f ∧ f 0 = 0 := by
  constructor
  · intro hf
    exact ⟨fun x hx => hf _ (h.W_le_W' hx),
      by simpa [ivec_single] using hf _ (T.single_mem_W' 1)⟩
  · rintro ⟨hf, h0⟩ x hx
    simpa [ivec_single, h0] using hf _ ((T.mem_W' x).mp hx)

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_zap (h : T.Stable) {f : Box d → R} (hf : Kills T.W f) :
    Kills T.W' (f - Pi.single 0 (f 0)) := by
  rw [h.kills_W'_iff]
  refine ⟨fun x hx => ?_, by simp⟩
  rw [sub_dotProduct, hf x hx, single_dotProduct, ivec_apply, h.zero_coord hx]
  simp

lemma Stable.kills_W'_mat (h : T.Stable) {f : Box d → R}
    (hf : Kills T.W' f) (c : Rˣ) :
    Kills T.W' (f ᵥ* (rep d).mat c 0) := by
  rw [h.kills_W'_iff] at *
  refine ⟨h.kills_mat hf.1 _ _, ?_⟩
  rw [mat_eq, raw_diag, vecMul_smul, Pi.smul_apply, vecMul_diagonal, hf.2, zero_mul, smul_zero]

lemma Stable.exists_nonzero_kills (h : T.Stable) :
    ∃ f : Box d → ℂ, f ≠ 0 ∧ Kills T.W' f := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  exact ⟨T.row ℂ m, T.row_ne ℂ m, (h.kills_W'_iff _).mpr
    ⟨kills_ivec _ _ hm, T.row_zero _ _⟩⟩

variable (T)

lemma free_W' : Module.Free ℤ ((Box d → ℤ) ⧸ T.W') := by
  let f := (T.horizontal.mkQ.toAddMonoidHom.comp
    ((ivec ℂ).comp zap.toAddMonoidHom)).toIntLinearMap
  have hf : T.W' = LinearMap.ker f := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero T.horizontal (x := ivec ℂ (zap x))).symm
  rw [hf]
  have : Module.IsTorsionFree ℤ ((Box d → ℂ) ⧸ T.horizontal) := Module.IsTorsionFree.trans ℂ
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv f.quotKerEquivRange.symm

end Trial

section Frame

variable {B : Type} [Fintype B] [DecidableEq B] {W : Submodule ℤ (B → ℤ)} {r : ℕ}

/-- A quotient lattice coordinate system. -/
structure Frame (W : Submodule ℤ (B → ℤ)) (r : ℕ) where
  proj : Matrix (Fin r) B ℤ
  lift : Matrix B (Fin r) ℤ
  proj_lift : proj * lift = 1
  ker (x) : proj *ᵥ x = 0 ↔ x ∈ W

lemma Frame.exists_of_free (W : Submodule ℤ (B → ℤ)) [Module.Free ℤ ((B → ℤ) ⧸ W)] :
    ∃ r, Nonempty (Frame W r) := by
  have : Module.Finite ℤ ((B → ℤ) ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  let e := (Module.finBasis ℤ ((B → ℤ) ⧸ W)).equivFun
  let f := e.toLinearMap.comp W.mkQ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id
    (e.surjective.comp W.mkQ_surjective)
  refine ⟨_, ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change e (Submodule.Quotient.mk x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.Quotient.mk_eq_zero]

variable (F : Frame W r) {R : Type} [CommRing R]

omit [DecidableEq B] in
lemma Frame.kills (κ : Fin r → R) :
    Kills W (κ ᵥ* F.proj.map (Int.castRingHom R)) := by
  intro x hx
  rw [← dotProduct_mulVec, ← ivec_mulVec, (F.ker x).mpr hx, map_zero, dotProduct_zero]

lemma Frame.factor {f : B → R} (hf : Kills W f) :
    ∃ κ, f = κ ᵥ* F.proj.map (Int.castRingHom R) := by
  use f ᵥ* F.lift.map (Int.castRingHom R)
  have h (x : B → ℤ) := hf (x - F.lift *ᵥ (F.proj *ᵥ x)) ((F.ker _).mp (by
    rw [mulVec_sub, mulVec_mulVec, F.proj_lift, one_mulVec, sub_self]))
  ext i
  specialize h (Pi.single i 1)
  rw [map_sub, ivec_mulVec, ivec_mulVec, ivec_single, dotProduct_sub, dotProduct_mulVec,
    dotProduct_mulVec] at h
  simpa [sub_eq_zero] using h

end Frame

lemma Trial.exists_frame {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d) :
    ∃ r, Nonempty (Frame T.W' r) :=
  have := T.free_W'
  Frame.exists_of_free T.W'

end OAI.NumberTheory.Transcendence.PadicLogarithms

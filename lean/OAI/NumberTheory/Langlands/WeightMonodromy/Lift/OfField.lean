module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Base

/-!
# Finite models from number-field uniformizers

Bridge for the passive marker chamber argument: the packet of branches
over a sheet is equivariant with the roots in the arithmetic tube of a
finite model. In particular, a reading determined by the embedding of
the number field is marked in this model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

open NumberField AinfOrder

variable {p : ℕ} [Fact p.Prime]

private lemma inertia_dist [LocalInput p] {x : Cp p} (hx : x ∈ int p)
    {g : Gp p} (hg : g ∈ inertia p) :
    ‖g • x - x‖ < 1 := by
  obtain ⟨m, ⟨P, rfl⟩, _⟩ := LocalInput.pair hx hx
  have hd : dist (ev m.pi P) (P.coeff 0 : Cp p) < 1 := by
    rw [← ev_at_zero, ← P.X_mul_divX_add, map_add, map_add, map_mul, map_mul,
      ev_X, ev_X, ev_C, ev_C, dist_add_right, zero_mul, dist_zero_right, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (base_bounded.norm_ev _ m.norm_lt.le)).trans_lt m.norm_lt
  rw [← dist_eq_norm]
  apply (dist_triangle_max _ (P.coeff 0 : Cp p) _).trans_lt
  refine max_lt ?_ ((dist_comm _ _).trans_lt hd)
  rw [← base_fixed (P.coeff 0) hg, dist_smul]
  exact hd

variable {K : Type} [Field K] [NumberField K]

variable (σ : K →+* Cp p)

lemma alg_image (x : K) : σ x ∈ alg p := by
  have : IsScalarTower ℚ (QpBar p) (Cp p) :=
    .of_algebraMap_eq' (Subsingleton.elim _ _)
  let f : K →ₐ[ℚ] Cp p := ⟨σ, fun x => map_ratCast σ x⟩
  obtain ⟨g, hg⟩ := (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (Cp p)
    (QpBar p) (fun _ => IsAlgClosed.splits _)).surjective f
  exact ⟨g x, DFunLike.congr_fun hg x⟩

/-- Branches in the packet of the given embedding. -/
abbrev SheetPacket :=
  {τ // sheet p τ 0 = sheet p σ 0}

variable [BoxBranchAPI] [LocalInput p]

def SheetPacket.ofInertia (g : inertia p) : SheetPacket σ :=
  ⟨(MulSemiringAction.toRingHom (Gp p) (Cp p) g).comp σ, by
    symm
    apply ((BoxBranchAPI.branch σ 0).sheet_iff _ _ le_rfl).mpr
    intro x
    simp only [sub_self, Int.toNat_zero, pow_zero, pow_one]
    refine inertia_dist (mem_int.mpr ⟨?_, alg_image σ _⟩) g.property
    rw [← eval_right p σ 0]
    exact (BoxBranchAPI.branch σ 0).eval_le _⟩

omit [BoxBranchAPI] in
private lemma orbit_card_ge (x : Cp p) (hx : x ∈ alg p)
    (hx₀ : 0 < ‖x‖) (hx₁ : ‖x‖ < 1) {e : ℕ} (he : ‖x‖ ^ e = (p : ℝ)⁻¹)
    (s : Finset (Cp p)) (hs : ∀ a, a ∈ s ↔ ∃ g ∈ inertia p, g • x = a) :
    e ≤ s.card := by
  have spos : 0 < s.card :=
    Finset.card_pos.mpr ⟨x, (hs _).mpr ⟨1, (inertia p).one_mem, one_smul _ _⟩⟩
  let z := ∏ a ∈ s, a
  have zn : ‖z‖ = ‖x‖ ^ s.card := by
    unfold z
    rw [norm_prod, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro a ha
    obtain ⟨g, -, rfl⟩ := (hs _).mp ha
    exact norm_action _ _
  have zl : ‖z‖ < 1 := zn.trans_lt (pow_lt_one₀ hx₀.le hx₁ spos.ne')
  have zmem : z ∈ base p := by
    refine mem_base.mpr ⟨mem_int.mpr ⟨zl.le, prod_mem ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨g, -, rfl⟩ := (hs _).mp ha
      obtain ⟨x, rfl⟩ := hx
      rw [Cp.smul_algebraMap]
      exact ⟨_, rfl⟩
    · have stable (g) (hg : g ∈ inertia p) (a) (ha : a ∈ s) : g • a ∈ s := by
        obtain ⟨k, hk, rfl⟩ := (hs _).mp ha
        exact (hs _).mpr ⟨_, (inertia p).mul_mem hg hk, mul_smul ..⟩
      intro g hg
      refine (map_prod (MulSemiringAction.toRingHom (Gp p) (Cp p) g) _ _).trans ?_
      exact Finset.prod_nbij (g • ·) (stable _ hg) (MulAction.injective g).injOn
        (fun a ha => ⟨_, stable _ ((inertia p).inv_mem hg) _ ha, smul_inv_smul g a⟩)
        (fun _ _ => rfl)
  by_contra! lt
  exact (LocalInput.discrete (p := p) ⟨z, zmem⟩ zl).not_gt
    (he.symm.trans_lt ((pow_lt_pow_right_of_lt_one₀ hx₀ hx₁ lt).trans_eq zn.symm))

variable {σ} {π : 𝓞 K} {e : ℕ}

theorem exists_model (h : Uniform σ π e) :
    ∃ s : Finset (Cp p),
      (∀ a, a ∈ s ↔ ∃ g ∈ inertia p, g • σ π = a) ∧
      ‖σ π‖ ^ s.card = (p : ℝ)⁻¹ ∧
      (∀ a, a ∈ s ↔ ∃ τ : SheetPacket σ, τ.1 π = a) ∧
      Function.Injective (fun τ : SheetPacket σ => τ.1 π) := by
  classical
  have hn : Nat.card (SheetPacket σ) = e := (BoxBranchAPI.sheet h 0).multiplicity 0
  have : Finite (SheetPacket σ) := (Nat.card_pos_iff.mp (hn.symm ▸ h.pos)).2
  let := Fintype.ofFinite (SheetPacket σ)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hn
  have he : 0 < (e : ℝ) := Nat.cast_pos.mpr h.pos
  have hlt : ‖σ π‖ < 1 :=
    h.norm.trans_lt ((pRad_strictAnti p (one_div_pos.mpr he)).trans_eq (pRad_zero p))
  have hpow : ‖σ π‖ ^ e = (p : ℝ)⁻¹ := by
    have hd : Depth p (σ π) (1 / e) := h.norm
    rw [← norm_pow, (hd.pow e).norm_eq, mul_one_div_cancel he.ne']
    exact Real.rpow_neg_one _
  let f (τ : SheetPacket σ) := τ.1 π
  let s := Finset.univ.image f
  let t := s.filter fun a => ∃ g ∈ inertia p, g • σ π = a
  have hs (a) : a ∈ s ↔ ∃ τ : SheetPacket σ, τ.1 π = a := by simp [s, f]
  have ht (a) : a ∈ t ↔ ∃ g ∈ inertia p, g • σ π = a := by
    apply Finset.mem_filter.trans
    refine and_iff_right_of_imp ?_
    rintro ⟨g, hg, rfl⟩
    exact (hs _).mpr ⟨SheetPacket.ofInertia σ ⟨g, hg⟩, rfl⟩
  have ub : s.card ≤ e := Finset.card_image_le.trans_eq hn
  have lb := orbit_card_ge (σ π) (alg_image _ _) ((pRad_pos ..).trans_eq h.norm.symm)
    hlt hpow t ht
  have eq : t = s := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (ub.trans lb)
  rw [eq] at lb ht
  have eq' := ub.antisymm lb
  refine ⟨s, ht, by rwa [eq'], hs, ?_⟩
  have inj := Finset.card_image_iff.mp (eq'.trans hn.symm)
  simpa using inj

namespace Model

variable (h : Uniform σ π e)

/-- Finite model given a global embedding and uniformizer there. -/
def ofField : Model p where
  pi := σ π
  alg := alg_image σ _
  roots := (exists_model h).choose
  mem := (exists_model h).choose_spec.1
  norm_eq := (exists_model h).choose_spec.2.1

lemma ofField_pi : (ofField h).pi = σ π := rfl

lemma mem_ofField_roots (a) :
    a ∈ (ofField h).roots ↔ ∃ τ : SheetPacket σ, τ.1 π = a :=
  (exists_model h).choose_spec.2.2.1 a

def sheetEquiv : SheetPacket σ ≃ (ofField h).roots :=
  Equiv.ofBijective
    (fun τ => ⟨τ.1 π, (mem_ofField_roots h _).mpr ⟨τ, rfl⟩⟩)
    ⟨fun _ _ heq => (exists_model h).choose_spec.2.2.2 (congrArg Subtype.val heq),
      fun a => by
        obtain ⟨τ, hτ⟩ := (mem_ofField_roots h _).mp a.2
        exact ⟨τ, Subtype.ext hτ⟩⟩

lemma sheetEquiv_apply (τ) : (sheetEquiv h τ).1 = τ.1 π := rfl

lemma sheetEquiv_ofInertia (g : inertia p) :
    (sheetEquiv h (SheetPacket.ofInertia σ g)).1 = (g : Gp p) • (ofField h).pi := rfl

end Model
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift

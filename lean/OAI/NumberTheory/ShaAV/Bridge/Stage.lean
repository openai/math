module

public import OAI.NumberTheory.ShaAV.Bridge.Realize
import OAI.NumberTheory.ShaAV.Bridge.Plane

/-!
# Stage construction

Adapted from `ShaFiniteness.Spec.{Stage,Action}`. From all jobs
collected in a catalog, put the roster over one field, adjoin
the unit and the pole root, then assemble a single set of dynamic data.
In particular the same field, parameter and pole are used for every
switch and are provided to the matrix theorem.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits MX

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : Mark X u}

private def permute {n : ℕ} (f : X ≃+ X) : X.torsion n ≃+ X.torsion n where
  toFun x := ⟨f x, by rw [X.mem_torsion, ← map_nsmul, (X.mem_torsion ..).mp x.2, map_zero]⟩
  invFun x := ⟨f.symm x, by rw [X.mem_torsion, ← map_nsmul, (X.mem_torsion ..).mp x.2, map_zero]⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

variable {K : Amb} [NumberField K]

private def action (d : X.Defined F) (m : Mark X u) (σ : Gal(K/ℚ)) : u.Γ ≃+ u.Γ :=
  m.trans ((permute (d (branch F σ).property).actEquiv).trans m.symm)

private lemma action_eq (d : X.Defined F) (m : Mark X u) (σ : Gal(K/ℚ)) (t) :
    mark m (action d m σ t) = (X.auto d).act (branch F σ) (mark m t) :=
  congrArg Subtype.val (m.apply_symm_apply _)

omit [NumberField K] in
private lemma residue {q : Nat.Primes} {e : Pad q} {n} (h : LargeResidue K e n) :
    ∃ S : Finset ℂ, n < S.card ∧
      (∀ x ∈ S, x ∈ K ∧ ‖e x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖e (x - y)‖ = 1 := by
  obtain ⟨_, hf, hn, hs, hp⟩ := h
  exact ⟨hf.toFinset, hn.trans_eq (Set.ncard_eq_toFinset_card _ hf), fun _ hx => hs _ (hf.mem_toFinset.mp hx),
    fun _ hx _ hy => hp (hf.mem_toFinset.mp hx) (hf.mem_toFinset.mp hy)⟩

variable [MetricKit] [X.Standard] [X.Algebraic] [NumberField F]

private lemma action_inertia (facts : Facts X) {C : Catalog d S p m} (h : C.Holds K)
    {q} (good : Good X F q) {w : FinEmb K q} {σ τ : Gal(K/ℚ)}
    (hi : IsInertia w (σ * τ⁻¹)) :
    action d m σ = action d m τ := by
  refine AddEquiv.ext fun t => m.injective (Subtype.ext ?_)
  change mark m _ = mark m _
  rw [action_eq, action_eq]
  refine branch_inertia h.le good.unram (h.fix t) ?_ hi
  intro e g i hg
  have hn : (EC.World.fin e).v u.D = 1 := by
    rw [EC.World.v_nat_unit, u.D_dyadic]
    exact fun hd => good.odd ((Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).mp
      (q.property.dvd_of_dvd_pow hd))
  have hx := (h.fix t).smooth.act i
  refine X.eq_of_nsmul_eq (good.slack e) hn ?_
    (facts.inertia e ((X.auto_smooth_iff d).mp hx) (d g.property) hg)
  rw [← GAction.act_nsmul, ← GAction.act_nsmul, mark_tors,
    GAction.act_zero, GAction.act_zero]

/-- Choose a single common arena from a catalog. -/
lemma stage [ArchTorusKit] (facts : Facts X)
    (good : ∀ q ∉ S, Good X F q) (imag : Complex.I ∈ F)
    (dim : u.dim = X.g) (many : Module.finrank ℚ F ≤ u.Y) (hr : Room S u)
    (C : Catalog d S p m) :
    ∃ A : DynData X, A.u = u ∧ F ≤ A.K ∧
      (∀ q ∈ A.need, q ∉ S) ∧ ∃ q, A.arena.Prepared q := by
  obtain ⟨K₁, _, _, T, θ, h₁, hp, mem, unit, arch, rel⟩ :=
    launch hr C.L C.source
  change C.Holds K₁ at h₁
  have d₁ := d.mono h₁.le
  let Z := ⋃ k ∈ Set.Iic u.D, (fun z => k • z) '' C.Z
  have hf : Z.Finite := (Set.finite_Iic _).biUnion (fun _ _ => C.finite.image _)
  have hz : ∀ z ∈ Z, X.Rat K₁ z := by
    intro z hz
    obtain ⟨_, _, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hz
    exact d₁.rat_nsmul _ (C.rat h₁ x hx)
  obtain ⟨K, _, _, b, le, pole, calm, hv⟩ := plane d₁ T Z hf hz C.Z.ncard
  obtain ⟨unram, exc, ready⟩ := rel K calm
  have h : C.Holds K := fun i => (h₁ i).trans le
  have out q (hq : q ∈ needed K p S) : q ∉ S := by
    rcases hq with rfl | h
    · exact C.timing.clean
    · exact h.1
  have usePole q (hq : q ∈ needed K p S) : q ∈ T ∨ ¬Unram K q :=
    Or.imp (fun he : q = p => he.symm ▸ hp) And.right hq
  let A : DynData X := {
    u, dim, K
    defined := d.mono h.le
    p
    p_large := C.timing.low
    p_small := C.timing.high
    unram
    imag := ⟨⟨_, h.le imag⟩, Subtype.ext Complex.I_sq⟩
    theta := ⟨θ, le mem⟩
    theta_unit := fun q v => by
      obtain ⟨e, rfl⟩ := padRes_surjective _ _ v
      exact unit q e
    theta_arch := fun v => by
      obtain ⟨g, hg⟩ := embC_surjective K v.toRatAlgHom
      exact le_of_eq_of_le (congrArg _ (AlgHom.congr_fun hg _).symm) (arch g)
    exc := S
    exc_cost := exc
    active := active F K
    active_many := by
      exact_mod_cast (active_many h.le).trans (Nat.mul_le_mul_right _ many)
    active_inertia := fun q hq _ _ _ => active_both h.le (good q hq).unram
    action := action d m
    action_inertia := fun q hq _ _ _ => action_inertia facts h (good q hq)
    tor := m
    Z := C.Z
    finite := C.finite
    rat := C.rat h
    full := C.full
    b, pole
    avoid := fun q hq e k hk z hz => by
      apply (hv q (usePole q hq) e).2
      · simpa [((good q (out q hq)).slack e)] using X.weight_upper (.fin e) 0
      · exact Set.mem_iUnion₂.mpr ⟨k, Nat.le_of_dvd u.D_pos hk, z, hz, rfl⟩
    largeResidue := fun q hq e => residue (hv q (usePole q hq) e).1
  }
  have c : Compatible A C := ⟨good, ready, Set.Subset.rfl, rfl, action_eq d m⟩
  exact ⟨A, rfl, h.le, out, c.prepared facts⟩

end SAV.Bridge

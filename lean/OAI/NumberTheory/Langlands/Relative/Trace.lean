module

public import OAI.NumberTheory.Langlands.Relative.WeilBasic
public import OAI.GroupTheory.Langlands.WeilTransfer

/-!
# The transfer trace

With relative data `E → G` and class map `ψ`, transfer gives a trace
`E → A`. We collect formulas, in particular the behavior on restriction
to a subgroup: the norm of the smaller trace recovers the original trace.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Relative

open GroupTheory.Langlands RepresentationTheory.Langlands

open CFT

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)

/-- Transfer trace (use with G finite). -/
@[expose] def trace : E →* A :=
  ver p.ker.subtype R.kerHom

/-- Product computing trace with right coset representatives `s`.
Here `t i` is also a family of representatives such that `t i` lifts
`p (s i * x)`, and `s i` occurs somewhere among the `t`'s.
(The standard case `t i = s (i * p x)` suffices within one group.
The flexibility is for product indexings.) -/
theorem trace_prod' (x) {I : Type*} [Fintype I] (s t : I → E)
    (hs : Function.Bijective (p ∘ s))
    (ht : ∀ i, p (t i) = p (s i * x))
    (hs' : ∀ i, ∃ j, t j = s i) :
    R.trace x = ∏ i, R.ψ (s i * x / t i) := by
  let r i := (t i)⁻¹
  have hr : Function.Bijective (p ∘ r) := by
    have : p ∘ r = Inv.inv ∘ (· * p x) ∘ (p ∘ s) := by ext; simp [r, ht]
    rw [this]
    exact inv_bijective.comp ((Group.mulRight_bijective _).comp hs)
  have eq (y z : E) :
      (y : E ⧸ p.ker.subtype.range) = z ↔ p y = p z := by
    rw [QuotientGroup.eq, Subgroup.range_subtype, MonoidHom.mem_ker, map_mul, map_inv,
      inv_mul_eq_one]
  let b i : p.ker := ⟨s i * x / t i, by change p _ = 1; rw [map_div, ht, div_self']⟩
  refine ver_eval p.ker.subtype R.kerHom Subtype.val_injective x r ⟨?_, ?_⟩ b ?_
  · exact fun i j h => hr.1 ((eq _ _).mp h)
  · intro g
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨i, hi⟩ := hr.2 (p z)
    exact ⟨i, (eq _ _).mpr hi⟩
  · intro i
    obtain ⟨j, hj⟩ := hs' i
    refine ⟨j, ?_⟩
    change (t j)⁻¹ * (s i * x / t i) = _
    rw [hj, ← mul_div_assoc, inv_mul_cancel_left, div_eq_mul_inv]

theorem trace_prod [Fintype G] (x) (s : G → E) (hs : ∀ g, p (s g) = g) :
    R.trace x = ∏ g, R.ψ (s g * x / s (g * p x)) :=
  R.trace_prod' x s _ (by rw [show p ∘ s = id from funext hs]; exact Function.bijective_id)
    (by simp [hs]) (fun i => ⟨i / p x, by rw [div_mul_cancel]⟩)

theorem trace_ker [Fintype G] (x) (hx : p x = 1) : R.trace x = ∏ g, ρ g (R.ψ x) := by
  rw [R.trace_prod x R.sec R.sec_spec]
  simp only [hx, mul_one, R.conj _ hx, sec_spec]

variable {E' G' A' : Type} [Group E'] [Group G'] [CommGroup A']
  {p' : E' →* G'} {ρ' : Act G' A'} (R' : Relative p' ρ')

/-- Trace preserves isomorphisms at the finite quotient level. -/
theorem trace_iso [Finite G'] (f : G' →* G) (φ : E' →* E) (i : A' →* A)
    (hf : Function.Bijective f)
    (hp : ∀ x, p (φ x) = f (p' x))
    (hc : ∀ x, p' x = 1 → R.ψ (φ x) = i (R'.ψ x))
    (x) : R.trace (φ x) = i (R'.trace x) := by
  let := Fintype.ofFinite G'
  rw [R.trace_prod' _ (fun g => φ (R'.sec g)) (fun g => φ (R'.sec (g * p' x))) ?_ ?_ ?_,
    R'.trace_prod _ _ R'.sec_spec, map_prod]
  · refine Finset.prod_congr rfl fun g _ => ?_
    rw [← map_mul, ← map_div, hc _ (by simp)]
  · rwa [show p ∘ _ = f by funext; simp [hp]]
  · simp [hp]
  · exact fun g => ⟨g / p' x, by rw [div_mul_cancel]⟩

/-- Trace on restriction is given by a norm. -/
theorem trace_norm_prod [Finite G'] (f : G' →* G) (φ : E' →* E) (i : A' →* A)
    (hp : ∀ x, p (φ x) = f (p' x))
    (hc : ∀ x, p' x = 1 → R.ψ (φ x) = i (R'.ψ x))
    {I : Type*} [Fintype I] (r : I → G)
    (hr : Function.Bijective (fun j : I × G' => r j.1 * f j.2))
    (x) : R.trace (φ x) = ∏ j, ρ (r j) (i (R'.trace x)) := by
  let := Fintype.ofFinite G'
  let s (j : I × G') := R.sec (r j.1) * φ (R'.sec j.2)
  rw [R.trace_prod' _ s (fun j => s (j.1, j.2 * p' x)) ?_ ?_ ?_,
    Fintype.prod_prod_type, R'.trace_prod _ _ R'.sec_spec]
  · simp only [map_prod]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun g _ => ?_
    dsimp only [s]
    rw [mul_assoc, R.ratio_mul_left _ (by simp [hp]), ← map_mul, ← map_div,
        hc _ (by simp), sec_spec]
  · rwa [show p ∘ s = (fun j => r j.1 * f j.2) by funext; simp [s, hp]]
  · simp [s, hp, mul_assoc]
  · exact fun j => ⟨(j.1, j.2 / p' x), by dsimp only; rw [div_mul_cancel]⟩

theorem trace_norm [Finite G'] (f : G' →* G) (φ : E' →* E) (i : A' →* A)
    (hf : Function.Injective f)
    (hp : ∀ x, p (φ x) = f (p' x))
    (hc : ∀ x, p' x = 1 → R.ψ (φ x) = i (R'.ψ x))
    [Fintype (G ⧸ f.range)] (s : CosetSection f)
    (x) : R.trace (φ x) = ∏ j, ρ (s j) (i (R'.trace x)) := by
  apply R.trace_norm_prod R' f φ i hp hc s
  constructor
  · rintro ⟨x, g⟩ ⟨y, h⟩ e
    change s x * f g = s y * f h at e
    have := congrArg (fun g : G => (g : G ⧸ f.range)) e
    simp at this
    subst y
    exact Prod.ext rfl (hf (mul_left_cancel e))
  · exact fun g => ⟨(_, _), s.mul_tail g⟩

theorem trace_fixed [Finite G] (x) (g) : ρ g (R.trace x) = R.trace x := by
  obtain ⟨y, rfl⟩ := R.surj g
  have h := R.trace_iso R (MulAut.conj (p y)).toMonoidHom (MulAut.conj y).toMonoidHom
    (ρ (p y)) (MulAut.conj (p y)).bijective
    (fun z => by change p (y * z * y⁻¹) = _; rw [map_mul, map_mul, map_inv]; rfl)
    (fun z hz => by
      change R.ψ (y * z * y⁻¹) = _
      rw [← div_eq_mul_inv]
      exact R.conj y hz) x
  refine h.symm.trans ?_
  change R.trace (y * x * y⁻¹) = _
  rw [map_mul, map_mul, map_inv, mul_comm _ (R.trace x), mul_inv_cancel_right]

/-- Compute trace by transfer along a presentation of the kernel. -/
theorem trace_ver {D : Type*} [Group D] (j : D →* E) (χ : D →* A)
    (hj : Function.Injective j) (hr : j.range = p.ker) (hc : ∀ x, χ x = R.ψ (j x)) (x) :
    R.trace x = ver j χ x := by
  let φ : D →* p.ker := j.codRestrict _ (fun y => by rw [← hr]; exact ⟨_, rfl⟩)
  have : χ = R.kerHom.comp φ := MonoidHom.ext hc
  rw [this]
  exact ver_natural p.ker.subtype R.kerHom j (.id _) φ Subtype.val_injective hj (fun _ => rfl)
    (fun y => by rw [Subgroup.range_subtype, hr]; exact id)
    (by rw [hr, Subgroup.range_subtype]) x

/-- Compare transfers when the kernel is the same. -/
theorem trace_ver_trace [Finite G] [Finite G'] (φ : E' →* E) (i : A' →* A)
    (hφ : Function.Injective φ)
    (hr : p'.ker.map φ = p.ker)
    (hc : ∀ x, p' x = 1 → i (R'.ψ x) = R.ψ (φ x)) (x) :
    R.trace x = i (ver φ R'.trace x) := by
  have hle : p.ker ≤ φ.range := by
    rw [← hr]
    exact Subgroup.map_le_range _ _
  have hk : p.ker.FiniteIndex := by
    constructor
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  have := Subgroup.finiteIndex_of_le hle
  have : p'.ker.subtype.range.FiniteIndex := by
    constructor
    rw [Subgroup.range_subtype, Subgroup.index_ker]
    exact Nat.card_pos.ne'
  unfold trace
  rw [← ver_comp φ _ _ hφ Subtype.val_injective, map_ver]
  refine R.trace_ver (φ.comp p'.ker.subtype) _ (hφ.comp Subtype.val_injective)
    ?_ (fun y => hc y y.prop) x
  rw [MonoidHom.range_comp, Subgroup.range_subtype, hr]

section Restrict

variable (H : Subgroup G)

variable (p) in
/-- Restricted projection. -/
@[expose] def sub : H.comap p →* H :=
  (p.comp (H.comap p).subtype).codRestrict _ (fun x => x.prop)

theorem sub_eq_one_iff (x : H.comap p) : sub p H x = 1 ↔ p x = 1 :=
  Subtype.ext_iff

/-- Restrict to the preimage. -/
def res : Relative (sub p H) (ρ.comp H.subtype) where
  surj y := by
    obtain ⟨x, hx⟩ := R.surj y
    exact ⟨⟨x, show p x ∈ H from hx.symm ▸ y.prop⟩, Subtype.ext hx⟩
  ψ x := R.ψ x
  mul hx hy := R.mul ((sub_eq_one_iff H _).mp hx) ((sub_eq_one_iff H _).mp hy)
  conj x _ hy := R.conj x ((sub_eq_one_iff H _).mp hy)

theorem res_psi (x) : (R.res H).ψ x = R.ψ x := by rfl

theorem res_cls :
    (R.res H).cls = H2.map ρ _ H.subtype (.id _) (by intro _ _; rfl) R.cls :=
  (R.res H).cls_map R H.subtype (H.comap p).subtype (.id _) _ (fun _ => rfl) (fun _ _ => rfl)

theorem Onto.res {R : Relative p ρ} (h : R.Onto) : (R.res H).Onto := by
  intro a
  obtain ⟨x, hx, rfl⟩ := h a
  exact ⟨⟨x, show p x ∈ H from hx.symm ▸ H.one_mem⟩, Subtype.ext hx, rfl⟩

theorem trace_ver_res [Finite G] (x) :
    R.trace x = ver (H.comap p).subtype (R.res H).trace x := by
  refine R.trace_ver_trace (R.res H) _ (.id _) Subtype.val_injective ?_ (fun _ _ => rfl) x
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (sub_eq_one_iff H z).mp hz
  · intro hy
    change p y = 1 at hy
    exact ⟨⟨y, show p y ∈ H from hy.symm ▸ H.one_mem⟩, Subtype.ext hy, rfl⟩

theorem trace_res_fixed [Finite G] (x : H.comap p)
    (h : ∀ g, ρ g ((R.res H).trace x) = (R.res H).trace x) :
    R.trace x = (R.res H).trace x ^ H.index := by
  let := Fintype.ofFinite (G ⧸ H.subtype.range)
  have eq : H.index = Fintype.card (G ⧸ H.subtype.range) := by
    rw [← Nat.card_eq_fintype_card, Subgroup.range_subtype]
    rfl
  have h' := R.trace_norm (R.res H) H.subtype (H.comap p).subtype (.id _) Subtype.val_injective
    (fun _ => rfl) (fun _ _ => rfl) default x
  rw [eq]
  simp only [MonoidHom.id_apply, h, Finset.prod_const, Finset.card_univ] at h'
  exact h'

end Restrict

end OAI.NumberTheory.Langlands.Relative

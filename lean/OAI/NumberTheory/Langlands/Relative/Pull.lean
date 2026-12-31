module

public import OAI.NumberTheory.Langlands.Relative.Transition

/-!
# Further operations with relative data

* Pullback along subgroups or surjections.
* Compatibility (via transfer) of data at two levels; comparing
  traces in restrictions.
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.Relative

open GroupTheory.Langlands

open CFT

variable {E D G H A : Type} [Group E] [Group D] [Group G] [Group H] [CommGroup A]
  {p : E →* G} {q : D →* H} {ρ : Act G A} {τ : Act H A}
  (R : Relative p ρ) (S : Relative q τ)

/-- Pullback along the hom φ. -/
structure Pulls (φ : D →* E) : Prop where
  ker (x) : p (φ x) = 1 ↔ q x = 1
  covers : p.ker ≤ φ.range
  psi (x) : q x = 1 → S.ψ x = R.ψ (φ x)

variable {R S} {φ : D →* E}

theorem Pulls.map_ker (h : R.Pulls S φ) : q.ker.map φ = p.ker := by
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.ker x).mpr hx
  · intro hx
    obtain ⟨x, rfl⟩ := h.covers hx
    exact ⟨x, (h.ker x).mp hx, rfl⟩

theorem Pulls.onto (h : R.Pulls S φ) (hr : R.Onto) : S.Onto := by
  intro a
  obtain ⟨x, hx, rfl⟩ := hr a
  obtain ⟨x, rfl⟩ := h.covers hx
  rw [h.ker] at hx
  exact ⟨x, hx, h.psi x hx⟩

theorem Pulls.proper [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace A]
    [IsTopologicalGroup D]
    (h : R.Pulls S φ) (hr : R.Proper) (hφ : IsProperMap φ) : S.Proper := by
  have op : IsOpen (q.ker : Set D) := by
    rw [show (q.ker : Set D) = φ ⁻¹' (p.ker : Set E) from Set.ext fun x => (h.ker x).symm]
    exact hr.isOpen.preimage hφ.continuous
  refine ⟨op, ?_⟩
  let j (x : q.ker) : p.ker := ⟨φ x, (h.ker x).mpr x.prop⟩
  rw [show ⇑S.kerHom = R.kerHom ∘ j from funext fun x => h.psi _ x.prop]
  apply hr.isProperMap.comp
  exact isProperMap_of_comp_of_inj
    ((hφ.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
    (hφ.restrict (q.ker.isClosed_of_isOpen op)) Subtype.val_injective

variable (R φ)

theorem exists_pull (f : H →* G) (hf : Function.Injective f)
    (hτ : Equivariant ρ τ f (.id _)) (hp : ∀ x, p (φ x) = f (q x))
    (hφ : p.ker ≤ φ.range) (hq : Function.Surjective q) :
    ∃ S : Relative q τ, R.Pulls S φ ∧ S.cls = H2.map ρ τ f (.id _) hτ R.cls := by
  have ker (x) : p (φ x) = 1 ↔ q x = 1 := by rw [hp, map_eq_one_iff _ hf]
  let S : Relative q τ := {
    ψ := fun x => R.ψ (φ x)
    surj := hq
    mul := fun hx hy => by rw [map_mul]; exact R.mul ((ker _).mpr hx) ((ker _).mpr hy)
    conj := fun x _ hy => by
      rw [map_div, map_mul, R.conj _ ((ker _).mpr hy), hp]
      exact hτ _ _ }
  exact ⟨S, ⟨ker, hφ, fun _ _ => rfl⟩, S.cls_map R f φ _ _ hp (fun _ _ => rfl)⟩

theorem exists_pull_eq {q : D →* G} (hφ : Function.Surjective φ)
    (hp : ∀ x, p (φ x) = q x) :
    ∃ S : Relative q ρ, R.Pulls S φ ∧ S.cls = R.cls := by
  have hq : Function.Surjective q := (show p ∘ φ = q from funext hp) ▸ (R.surj.comp hφ)
  obtain ⟨S, hs, hc⟩ := R.exists_pull (τ := ρ) φ (.id _) Function.injective_id
    (fun _ _ => rfl) hp (fun x _ => hφ x) hq
  exact ⟨S, hs, hc.trans (H2.map_id _ _)⟩

variable {G' H' A' : Type} [Group G'] [Group H'] [CommGroup A']
  {p' : E →* G'} {q' : D →* H'} {ρ' : Act G' A'} {τ' : Act H' A'}
  (R' : Relative p' ρ') {S' : Relative q' τ'}

/-- Transfer compatibility of two levels (variant of Lowers). -/
structure Refines (f : G →* G') (i : A' →* A) : Prop where
  over (x) : p' x = f (p x)
  trace (x : f.ker.comap p) : i (R'.ψ x) = (R.res f.ker).trace x

variable {R R' φ} {f : G →* G'} {i : A' →* A}

theorem Refines.trace_pull [Finite G] [Finite H]
    (h : R.Refines R' f i) (d : R.Pulls S φ) (d' : R'.Pulls S' φ)
    (hφ : Function.Injective φ) (x) :
    i (S'.trace x) = S.trace x := by
  let K := f.ker.comap p
  have hk (y) : y ∈ K ↔ p' y = 1 := by rw [h.over]; rfl
  let e := MonoidHom.ofInjective hφ
  let j := e.symm.toMonoidHom.comp (K.subtype.codRestrict φ.range
    (fun y => d'.covers ((hk _).mp y.prop)))
  have hj (y) : φ (j y) = y := congrArg Subtype.val (e.apply_symm_apply _)
  have inj : Function.Injective j := by
    intro y z hyz
    exact Subtype.ext (by rw [← hj, ← hj z, hyz])
  have qker (y) : q' (j y) = 1 := by rw [← d'.ker, hj, ← hk]; exact y.prop
  have ran : j.range = q'.ker := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩; exact qker y
    · exact fun hz => ⟨⟨_, (hk _).mpr ((d'.ker z).mpr hz)⟩, hφ (hj _)⟩
  let χ := S'.kerHom.comp (j.codRestrict q'.ker qker)
  have hc : i.comp χ = (R.res f.ker).trace := by
    apply MonoidHom.ext
    intro y
    change i (S'.ψ (j y)) = _
    rw [d'.psi _ (qker y), hj]
    exact h.trace y
  rw [S'.trace_ver j χ inj ran (fun _ => rfl), map_ver, hc]
  have eq (y : K) : sub p f.ker y = 1 ↔ q (j y) = 1 := by
    rw [← d.ker, hj, sub_eq_one_iff]
  refine (S.trace_ver_trace (R.res f.ker) j (.id _) inj ?_ ?_ x).symm
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (eq y).mp hy
    · intro hz
      have hz' : z ∈ j.range := by
        rw [ran, MonoidHom.mem_ker, ← d'.ker, h.over, (d.ker _).mpr hz, map_one]
      obtain ⟨y, rfl⟩ := hz'
      exact ⟨y, (eq y).mpr hz, rfl⟩
  · intro y hy
    rw [d.psi _ ((eq y).mp hy), hj, res_psi]
    rfl

theorem Pulls.trace_res {q : D →* G} {S : Relative q ρ} [Finite G]
    (d : R.Pulls S φ) (hp : ∀ x, p (φ x) = q x)
    (L : Subgroup G) (x : L.comap q) (y : L.comap p) (h : φ x = y) :
    (R.res L).trace y = (S.res L).trace x := by
  let j := (φ.comp (L.comap q).subtype).codRestrict (L.comap p)
    (fun z => by change p (φ z) ∈ L; rw [hp]; exact z.prop)
  rw [← show j x = y from Subtype.ext h]
  refine (R.res L).trace_iso (S.res L) (.id _) j (.id _) Function.bijective_id
    (fun _ => Subtype.ext (hp _)) ?_ x
  intro z hz
  rw [res_psi, res_psi]
  exact (d.psi z ((sub_eq_one_iff L z).mp hz)).symm

variable (R)

theorem exists_refines [Finite G]
    (e : IsInflation ρ' ρ f i) (he : ∀ x, p' x = f (p x))
    (hr : Fundamental ρ R.cls) (u : H2 ρ')
    (hu : H2.map ρ' ρ f i e.equivariant u = R.cls ^ Nat.card f.ker) :
    ∃ R' : Relative p' ρ', R.Refines R' f i ∧ R'.cls = u ∧
      (∀ x, i (R'.trace x) = R.trace x) := by
  obtain rfl : p' = f.comp p := MonoidHom.ext he
  obtain ⟨R', h⟩ := R.exists_lower _ _ e
  exact ⟨R', ⟨he, h⟩, hr.injective e ((h.cls _).trans hu.symm), h.trace⟩

end OAI.NumberTheory.Langlands.Relative

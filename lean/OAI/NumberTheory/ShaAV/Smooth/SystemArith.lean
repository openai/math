module

public import OAI.NumberTheory.ShaAV.Smooth.System

/-!
# Field of definition of implicit systems

The linear choice of a square system may be made over any field of definition of
the data. Choose sparsest solutions, which are unique with given support.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

open OAI.NumberTheory.ShaFiniteness

section

private lemma exists_stable_affine
    {α ι : Type*} (val : α → ι → ℂ) (P : α → Prop)
    (hfin : ∀ x, (Function.support (val x)).Finite)
    (hex : ∃ x, P x)
    (haff : ∀ x y, P x → P y → ∀ t : ℂ,
      ∃ z, P z ∧ ∀ i, val z i = t * val x i + (1-t) * val y i) :
    ∃ x, P x ∧ ∀ (g : AutC),
      (∃ y, P y ∧ ∀ i, val y i = g (val x i)) →
      ∀ i, g (val x i) = val x i := by
  let size (x : α) := (Function.support (val x)).ncard
  obtain ⟨x, hx, hmin⟩ := (measure size).wf.has_min {x | P x} hex
  refine ⟨x, hx, ?_⟩
  rintro g ⟨y, hy, he⟩ i
  rw [← he]
  by_contra hne
  have hd : val y i - val x i ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨z, hz, hz'⟩ := haff x y hx hy (val y i / (val y i - val x i))
  have hz0 : val z i = 0 := by
    rw [hz']
    field_simp
    ring
  have hxi : i ∈ Function.support (val x) := by
    intro h
    exact hne (by rw [he, h, map_zero])
  apply hmin z hz
  change size z < size x
  refine Set.ncard_lt_ncard ⟨?_, fun h => h hxi hz0⟩ (hfin x)
  intro j hj h
  exact hj (by rw [hz', he j, h, map_zero, mul_zero, mul_zero, add_zero])

open MvPolynomial

lemma eval_map_conj {ι : Type*} (f : MvPolynomial ι ℂ) (g : AutC) (z : ι → ℂ) :
    eval (g ∘ z) (map g.toRingHom f) = g (eval z f) := by
  rw [eval_map]
  exact (eval₂_comp g.toRingHom z f).symm

lemma dPol_map_conj {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℂ) (g : AutC)
    (z v : ι → ℂ) :
    dPol (map g.toRingHom f) (g ∘ z) (g ∘ v) = g (dPol f z v) := by
  rw [dPol_apply, dPol_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_map, eval_map_conj, map_mul]
  rfl

end

namespace AV.Params
variable {X : AV}
open MvPolynomial

/-- The parameter matrix is fixed by a field automorphism. -/
def Stable (p : X.Params) (g : AutC) : Prop :=
  ∀ a j, g (p.mat a j) = p.mat a j

lemma Defined.stable {p : X.Params} {F : Amb} {g : AutC}
    (hp : p.Defined F) (hg : Fixes g F) : p.Stable g :=
  fun a j => hg _ (hp a j)

lemma Stable.eval_act {p : X.Params} {g : AutC} (hp : p.Stable g)
    (hX : X.Stable g) (y : X) (a : Fin X.g) :
    p.eval (X.act g y) a = g (p.eval y a) := by
  simp [Params.eval, hX.coord_act, hp _ _]

private lemma Row.act {p : X.Params} {x : X} {q : MvPolynomial X.ι ℂ} {A : Fin X.g → ℂ}
    (hr : p.Row x q A)
    (g : AutC) (hX : X.Stable g) (hp : p.Stable g) (hx : X.act g x = x) :
    p.Row x (map g.toRingHom q) (g ∘ A) := by
  intro y hy
  obtain ⟨z, rfl⟩ := hX.surjective y
  rw [hX.coord_act] at hy
  have hz : X.coord z X.den ≠ 0 := fun h => hy (by rw [h, map_zero])
  rw [← hx]
  have hdiff :
      X.aff (X.act g z) X.den - X.aff (X.act g x) X.den =
      g ∘ (X.aff z X.den - X.aff x X.den) := by
    funext j
    simp [PV.aff, hX.coord_act]
  rw [hdiff, eval_map_conj, hr z hz]
  simp [hp.eval_act hX]

namespace System

variable {p : X.Params} {x : X}

/-- Coefficients lying in the given subfield. -/
structure Defined (S : p.System x) (F : Amb) : Prop where
  coeff (i d) : (S.q i).coeff d ∈ F
  mat (i a) : S.A i a ∈ F

end System

private lemma exists_stable_row {p : X.Params} {x : X} (hx : p.Reg x) (i : X.ι) :
    ∃ q A, p.Row x q A ∧ (∀ v, dPol q 0 v = v i) ∧
      ∀ g : AutC, X.Stable g → p.Stable g → X.act g x = x →
        (∀ d, g (q.coeff d) = q.coeff d) ∧ (∀ a, g (A a) = A a) := by
  let P (r : MvPolynomial X.ι ℂ × (Fin X.g → ℂ)) : Prop :=
    p.Row x r.1 r.2 ∧ ∀ v, dPol r.1 0 v = v i
  let val (r : MvPolynomial X.ι ℂ × (Fin X.g → ℂ)) :=
    Sum.elim (fun d => r.1.coeff d) r.2
  have hfin (r) : (Function.support (val r)).Finite := by
    refine ((r.1.support.finite_toSet.image Sum.inl).union
      (Set.finite_range Sum.inr)).subset ?_
    rintro (d | a) h
    · exact Or.inl ⟨d, MvPolynomial.mem_support_iff.mpr h, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  have hex : ∃ r, P r := by
    obtain ⟨S⟩ := nonempty_system hx
    exact ⟨(S.q i, S.A i), S.eqn i, S.jac i⟩
  have haff : ∀ r s, P r → P s → ∀ t : ℂ,
      ∃ z, P z ∧ ∀ j, val z j = t * val r j + (1-t) * val s j := by
    rintro ⟨q,A⟩ ⟨u,B⟩ ⟨hr,hd⟩ ⟨hr',hd'⟩ t
    refine ⟨(C t * q + C (1-t) * u, t • A + (1-t) • B),
      ⟨(hr.scale t).add (hr'.scale _), ?_⟩, ?_⟩
    · intro v
      dsimp at hd hd' ⊢
      rw [dPol_add, dPol_mul, dPol_mul, dPol_C, dPol_C, eval_C, eval_C, hd, hd']
      ring
    · rintro (d | a)
      · exact (MvPolynomial.coeff_add _ _ _).trans (by rw [coeff_C_mul, coeff_C_mul]; rfl)
      · rfl
  obtain ⟨⟨q,A⟩, ⟨hr,hd⟩, h⟩ := exists_stable_affine val P hfin hex haff
  refine ⟨q,A,hr,hd,fun g hX hp h0 => ?_⟩
  have hg : ∃ y, P y ∧ ∀ j, val y j = g (val (q,A) j) := by
    refine ⟨(map g.toRingHom q, g ∘ A), ⟨hr.act g hX hp h0, ?_⟩, ?_⟩
    · intro v
      let w := g.symm ∘ v
      have hw : g ∘ w = v := by funext; simp [w]
      have hz : g ∘ (0 : X.ι → ℂ) = 0 := by funext; simp
      rw [← hw, ← hz, dPol_map_conj, hd]
      rfl
    · rintro (d | a)
      · exact coeff_map _ _ _
      · rfl
  exact ⟨fun d => h g hg (.inl d), fun a => h g hg (.inr a)⟩

theorem exists_defined_system {p : X.Params} {x : X} (hx : p.Reg x) :
    ∃ S : p.System x, ∀ F : Amb, X.Defined F → p.Defined F → X.Rat F x → S.Defined F := by
  choose q A hr hd h using exists_stable_row hx
  refine ⟨⟨q,A,hx.1,hd,hr⟩, fun F hX hp h0 => ⟨fun i d => ?_, fun i a => ?_⟩⟩
  · exact OAI.NumberTheory.ShaFiniteness.mem_iff_fixed.mpr fun g hg => (h i g (hX hg) (hp.stable hg) (h0.act hg)).1 d
  · exact OAI.NumberTheory.ShaFiniteness.mem_iff_fixed.mpr fun g hg => (h i g (hX hg) (hp.stable hg) (h0.act hg)).2 a

/-- A system respecting all fields of definition. -/
def system (p : X.Params) {x : X} (hx : p.Reg x) : p.System x :=
  (exists_defined_system hx).choose

lemma system_defined (p : X.Params) {x : X} (hx : p.Reg x)
    {F : Amb} (hX : X.Defined F) (hp : p.Defined F) (h0 : X.Rat F x) :
    (p.system hx).Defined F :=
  (exists_defined_system hx).choose_spec F hX hp h0

end AV.Params
end SAV

module
public import OAI.NumberTheory.ShaAV.AV.Basic

/-!
# Coordinate conjugation

Applied to place the archimedean estimates in standard complex absolute value.
The underlying points are unchanged; only the presentation is conjugated.
-/

@[expose] public section
noncomputable section

namespace SAV
open OAI.NumberTheory.ShaFiniteness

namespace PV

theorem Normalized.map_aut {ι : Type} [LinearOrder ι] {v : ι → ℂ} (h : Normalized v)
    (e : AutC) : Normalized (e ∘ v) := by
  obtain ⟨i,h1,h0⟩ := h
  exact ⟨i, by simp [h1], fun j hj => by simp [h0 j hj]⟩

variable (X Y : PV) (e : AutC)

/-- Change projective coordinates by a field automorphism. -/
abbrev conj : PV where
  pts := X
  ι := X.ι
  coord x := e ∘ X.coord x
  coord_injective := by
    intro x y h
    exact X.coord_injective (funext fun i => e.injective (congr_fun h i))
  normalized x := (X.normalized x).map_aut e
  cut {u} hu h := by
    let v := e.symm ∘ u
    have hv : Normalized v := hu.map_aut e.symm
    have he : e.toRingHom ∘ v = u := funext fun i => e.apply_symm_apply _
    have hvan (d : ℕ) (P : MvPolynomial X.ι ℂ) (hd : P.IsHomogeneous d)
        (hX : ∀ x, P.eval (X.coord x) = 0) : P.eval v = 0 := by
      apply e.toRingHom.injective
      rw [MvPolynomial.map_eval, he, map_zero]
      apply h d _ (hd.map _)
      intro x
      exact (MvPolynomial.map_eval e.toRingHom _ _).symm.trans (by rw [hX, map_zero])
    obtain ⟨x,hx⟩ := X.cut hv hvan
    exact ⟨x, hx.symm ▸ he⟩

theorem conj_form {d : ℕ} {f : X → ℂ} :
    e ∘ f ∈ (X.conj e).forms d ↔ f ∈ X.forms d := by
  constructor
  · rintro ⟨P,hP,h⟩
    change P.IsHomogeneous d at hP
    refine ⟨_, hP.map e.symm.toRingHom, ?_⟩
    funext x
    have hx := congr_fun h x
    change MvPolynomial.aeval (e ∘ X.coord x) P = e (f x) at hx
    change MvPolynomial.aeval (X.coord x) (MvPolynomial.map e.symm.toRingHom P) = f x
    rw [MvPolynomial.aeval_eq_eval] at hx ⊢
    have hc : e.symm.toRingHom ∘ (e ∘ X.coord x) = X.coord x :=
      funext fun _ => e.symm_apply_apply _
    rw [← hc, ← MvPolynomial.map_eval, hx]
    exact e.symm_apply_apply _
  · rintro ⟨P,hP,rfl⟩
    change P.IsHomogeneous d at hP
    refine ⟨_, hP.map e.toRingHom, ?_⟩
    funext x
    change MvPolynomial.aeval (e.toRingHom ∘ X.coord x) (MvPolynomial.map e.toRingHom P) =
      e.toRingHom (MvPolynomial.aeval (X.coord x) P)
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval, MvPolynomial.map_eval]

theorem conj_top : (X.conj e).top = X.top := by
  unfold top
  apply congrArg TopologicalSpace.generateFrom
  have hs (f : X → ℂ) : Function.support (e ∘ f) = Function.support f :=
    Set.ext fun _ => not_congr (map_eq_zero e)
  apply Set.ext
  intro s
  constructor
  · rintro ⟨d,f,hf,rfl⟩
    let g := e.symm ∘ f
    have he : e ∘ g = f := funext fun _ => e.apply_symm_apply _
    exact ⟨d,g,(X.conj_form e).mp (by rwa [he]), he ▸ hs g⟩
  · rintro ⟨d,f,hf,rfl⟩
    exact ⟨d,e ∘ f,(X.conj_form e).mpr hf,(hs f).symm⟩

theorem conj_reg {f : X → Y} (hf : X.Reg Y f) : (X.conj e).Reg (Y.conj e) f := by
  intro x
  obtain ⟨d,g,hg,h⟩ := hf x
  refine ⟨d,e ∘ g, (map_ne_zero e).mpr hg, fun i => ?_⟩
  have he : (e ∘ g) * ((Y.conj e).var i ∘ f) = e ∘ (g * (Y.var i ∘ f)) :=
    funext fun _ => (map_mul e _ _).symm
  rw [he]
  exact (X.conj_form e).mpr (h i)

/-- Transport forms since coordinate definitions agree by multiplicativity. -/
theorem conj_prod_forms (d : ℕ) :
    ((X.conj e).prod (Y.conj e)).forms d = ((X.prod Y).conj e).forms d := by
  have he : ((X.conj e).prod (Y.conj e)).coord = ((X.prod Y).conj e).coord :=
    funext fun _ => funext fun _ => (map_mul e _ _).symm
  unfold forms ev
  rw [he]

end PV

/-- Conjugate abelian variety (same underlying group). -/
abbrev AV.conj (X : AV) (e : AutC) : AV where
  toPV := X.toPV.conj e
  add := X.add
  irred := by
    unfold PV.Irred
    rw [X.toPV.conj_top]
    exact X.irred
  reg_add := by
    intro x
    obtain ⟨d,g,hg,h⟩ := PV.conj_reg _ _ e X.reg_add x
    refine ⟨d,g,hg,fun i => ?_⟩
    rw [PV.conj_prod_forms]
    exact h i
  reg_neg := PV.conj_reg _ _ e X.reg_neg

end SAV

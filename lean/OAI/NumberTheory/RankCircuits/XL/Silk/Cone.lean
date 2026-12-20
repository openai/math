module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Rotation

/-! # A sampled cone -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


open Polynomial
universe u
variable {k C₀ : Type u} [Field k] [CommRing C₀]
variable {ι : k →+* C₀} {x y z : C₀} {ζ : k} {d r : ℕ}

def Samples (ι : k →+* C₀) (x z : C₀) : Prop :=
  ∀ a b : k, b ≠ 0 →
    ∃ (D : Type u) (_ : CommRing D) (_ : Nontrivial D) (φ : C₀ →+* D),
      φ x = φ (ι a) ∧ φ z = φ (ι b)

/-- Sample hypotheses serve instead of dimension theory. -/
structure Cone (ι : k →+* C₀) (x y z : C₀) (d r : ℕ) (ζ : k) : Prop where
  big : 1 < r
  tame : (r : k) ≠ 0
  split : RootUnits k
  root : IsPrimitiveRoot ζ r
  relation : ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
    y ^ r = ι a * x ^ r + ι b * z ^ (d * r)
  generates : ∀ S : Subring C₀, (∀ a, ι a ∈ S) →
    x ∈ S → y ∈ S → z ∈ S → ∀ v, v ∈ S
  samples : Samples ι x z

def plane (ι : k →+* C₀) (x z : C₀) : k[X][X] →+* C₀ :=
  eval₂RingHom (eval₂RingHom ι z) x

lemma RootUnits.infinite (u : RootUnits k) (big : 1 < r)
    (p : IsPrimitiveRoot ζ r) : Infinite k := by
  have hr := Nat.zero_lt_of_lt big
  refine ⟨fun _ => ?_⟩
  have sur : Function.Surjective (fun x : k => x ^ r) := by
    intro x
    rcases eq_or_ne x 0 with rfl|ne
    · exact ⟨0,zero_pow hr.ne'⟩
    exact u x (isUnit_iff_ne_zero.mpr ne) r hr
  exact p.ne_one big (Finite.injective_iff_surjective.mpr sur
    (p.pow_eq_one.trans (one_pow r).symm))

lemma Samples.injective [Infinite k] (h : Samples ι x z) :
    Function.Injective (plane ι x z) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have step (b : k) (nb : b ≠ 0) : p.map (evalRingHom b) = 0 := by
    refine zero_of_eval_zero _ (fun a => ?_)
    obtain ⟨D,_,_,φ,hx,hz⟩ := h a b nb
    have e : (φ.comp ι).comp (eval₂RingHom (evalRingHom b) a) =
        φ.comp (plane ι x z) := by
      ext <;> simp [plane,hx,hz]
    rw [eval_map]
    apply (φ.comp ι).injective
    rw [map_zero]
    change ((φ.comp ι).comp (eval₂RingHom (evalRingHom b) a)) p = _
    rw [e,RingHom.comp_apply,hp,map_zero]
  refine Polynomial.ext (fun i => ?_)
  rw [coeff_zero]
  refine eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : k)).infinite_compl.mono (fun b nb => ?_))
  change evalRingHom b (p.coeff i) = 0
  rw [←coeff_map,step b nb,coeff_zero]

section
variable {A : Type*} [CommRing A] [IsDomain A]

lemma RootUnits.poly (u : RootUnits A) : RootUnits A[X] := by
  intro p hp n hn
  obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp hp
  obtain ⟨b,rfl⟩ := u a ha n hn
  exact ⟨C b, (map_pow ..).symm⟩

lemma branch_good [UniqueFactorizationMonoid A]
    (hr : 0 < r) (tame : IsUnit (r : A)) {a b : A} (ha : IsUnit a) (hb : b ≠ 0) :
    Squarefree (C a * X ^ r + C b) ∧ ¬ IsUnit (C a * X ^ r + C b) := by
  constructor
  · rw [squarefree_iff_irreducible_sq_not_dvd_of_exists_irreducible ⟨X,irreducible_X⟩]
    intro p hp dvd
    have dd := pow_sub_one_dvd_derivative_of_pow_dvd ((sq p).symm ▸ dvd)
    rw [show 2-1 = 1 from rfl,pow_one,map_add,derivative_C,add_zero,
      derivative_C_mul,derivative_X_pow,
      (ha.map C).dvd_mul_left,(tame.map C).dvd_mul_left] at dd
    have dx := (hp.dvd_symm irreducible_X (hp.prime.dvd_of_dvd_pow dd)).trans
      ((dvd_mul_right _ _).trans dvd)
    rw [X_dvd_iff,coeff_add,coeff_C_zero,coeff_C_mul,
      coeff_X_pow,ite_eq_right hr.ne,mul_zero,zero_add] at dx
    exact hb dx
  intro unit
  obtain ⟨v,_,e⟩ := Polynomial.isUnit_iff.mp unit
  have := congrArg (fun p => p.coeff r) e
  exact ha.ne_zero (by simpa [coeff_C,hr.ne',coeff_X_pow] using this.symm)
end

lemma plane_C (a : k) : plane ι x z (C (C a)) = ι a := by simp [plane]
lemma plane_X : plane ι x z X = x := by simp [plane]
lemma plane_Z : plane ι x z (C X) = z := by simp [plane]

lemma cast_unit_poly {A : Type*} [CommRing A] (h : IsUnit (r : A)) :
    IsUnit (r : A[X]) := by simpa using h.map C

lemma Cone.rotates (h : Cone ι x y z d r ζ) :
    Rotates (plane ι x z) y (C (C ζ)) r := by
  have := h.split.infinite h.big h.root
  obtain ⟨a,b,na,nb,e⟩ := h.relation
  have hr := Nat.zero_lt_of_lt h.big
  have tame := cast_unit_poly (isUnit_iff_ne_zero.mpr h.tame)
  have g : Generates (plane ι x z) y := by
    intro S base hy
    exact h.generates S (fun v => by simpa only [plane_C] using base (C (C v)))
      (by simpa only [plane_X] using base X) hy (by simpa only [plane_Z] using base (C X))
  have good := branch_good hr tame ((isUnit_iff_ne_zero.mpr na).map C)
    (b := C b * X ^ (d*r)) (mul_ne_zero (by simpa) (pow_ne_zero _ X_ne_zero))
  refine g.rotates h.samples.injective hr (cast_unit_poly tame)
    ((h.root.map_of_injective C_injective).map_of_injective C_injective)
    good.1 good.2 ?_ h.split.poly.poly
  simp only [e,map_add,map_mul,map_pow,plane_X,plane_C,plane_Z]

theorem Cone.realize (h : Cone ι x y z d r ζ)
    {n : ℕ} {w : Twist} {η : C₀} (hn : 0 < n)
    (hw : (η = 1 ∧ w = Twist.scalar n) ∨ (η = ι ζ ∧ w = Twist.norm r)) :
    ∃ (L : Type u) (_ : Field L) (j : C₀ →+* L) (τ : L ≃+* L),
      Function.Injective j ∧
      (∀ a, τ (j (ι a)) = j (ι a)) ∧
      τ (j x) = j x ∧ τ (j y) = j η * j y ∧ τ (j z) = j z ∧
      Sealed (imageSpan j) ∧
      (Noeth (imageSpan j) (imageSpan j) → Burns (imageSpan j) τ n w) := by
  obtain ⟨L,_,j,τ,inj,base,turn,s,b⟩ := h.rotates
  refine ⟨L,inferInstance,j,?_⟩
  rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨1,inj,fun _ => rfl,rfl,by simp,rfl,s,
      fun _ => Twist.burns_scalar hn (fun _ _ => rfl)⟩
  exact ⟨τ,inj,fun a => by simpa only [plane_C] using base (C (C a)),
    by simpa only [plane_X] using base X,
    by simpa only [plane_C] using turn,
    by simpa only [plane_Z] using base (C X),
    s, fun noeth => b noeth n hn⟩

end OAI.NumberTheory.RankCircuits.XL.Silk

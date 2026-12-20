module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Sight
public import OAI.NumberTheory.RankCircuits.XL.Pit.Bands
public import OAI.NumberTheory.RankCircuits.XL.Pit.Face

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

private def Canon (a : F p) (u : ℤ_[p]) :=
  𝔯 p u = a ∧ (u = 0 ∨ u ^ ((p : ℕ)-1) = 1)

private lemma nd (p : Nat.Primes) : ¬ (p : ℕ) ∣ (p : ℕ)-1 :=
  Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt p.2.one_lt) (Nat.sub_lt p.2.pos Nat.zero_lt_one)

private lemma exists_canon (a : F p) : ∃ u, Canon a u := by
  by_cases ha : a = 0
  · exact ⟨0,(map_zero _).trans ha.symm,Or.inl rfl⟩
  obtain ⟨x,hx,e⟩ := lift_root p (a := algebraMap (F p) (kL p) a)
    (by rw [← map_pow,ZMod.pow_card_sub_one_eq_one ha,map_one]) (nd p)
  have fix (g : G p) : g x = x := eq_root p
    (by rw [← map_pow,e,map_one]) e (nd p) (by rw [← air_small,hx,AlgEquiv.commutes])
  obtain ⟨u,rfl⟩ := gloc_fixed_int p fix
    (norm_of_root p (Nat.sub_pos_of_lt p.2.one_lt).ne' e).le
  rw [small_int] at hx
  exact ⟨u,(algebraMap _ _).injective hx,
    Or.inr (ink_injective p (by rw [map_pow,map_one]; exact e))⟩

private lemma canon_unique {a : F p} {x y} (hx : Canon a x) (hy : Canon a y) : x = y := by
  by_cases ha : a = 0
  · have eq {x} (h : Canon a x) : x = 0 := by
      apply h.2.resolve_right
      intro e
      apply zero_ne_one' (F p)
      have := congrArg (𝔯 p) e
      rwa [map_pow,h.1,ha,zero_pow (Nat.sub_pos_of_lt p.2.one_lt).ne',map_one] at this
    exact (eq hx).trans (eq hy).symm
  have root {x} (h : Canon a x) : ink p x ^ ((p : ℕ)-1) = 1 := by
    rw [← map_pow,h.2.resolve_left _,map_one]
    rintro rfl
    exact ha (h.1.symm.trans (map_zero _))
  apply ink_injective p
  apply eq_root p (root hx) (root hy) (nd p)
  simpa only [ink,small_int] using congrArg (algebraMap (F p) (kL p)) (hx.1.trans hy.1.symm)

@[no_expose] def teich (p : Nat.Primes) : F p →* ℤ_[p] where
  toFun a := (exists_canon a).choose
  map_one' := canon_unique (exists_canon _).choose_spec ⟨map_one _,Or.inr (one_pow _)⟩
  map_mul' a b := by
    have x := (exists_canon a).choose_spec
    have y := (exists_canon b).choose_spec
    refine canon_unique (exists_canon _).choose_spec ⟨by rw [map_mul,x.1,y.1],?_⟩
    rcases x.2 with e|e
    · exact Or.inl (by rw [e,zero_mul])
    rcases y.2 with f|f
    · exact Or.inl (by rw [f,mul_zero])
    exact Or.inr (by rw [mul_pow,e,f,one_mul])

lemma red_teich (a : F p) : 𝔯 p (teich p a) = a := (exists_canon a).choose_spec.1

def rev {M : Type} [CommMonoid M] (r : G p →* M) : G p →* M where
  toFun g := r g⁻¹
  map_one' := by rw [inv_one,map_one]
  map_mul' _ _ := by rw [mul_inv_rev,map_mul,mul_comm]

lemma rev_val {M : Type} [CommMonoid M] (r : G p →* M) (g) : rev r g = r g⁻¹ := rfl

lemma char_cancel {M : Type} [CommMonoid M] (r : G p →* M) (g) : r g * r g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

lemma rev_cont {M : Type} [CommMonoid M] [TopologicalSpace M]
    {r : G p →* M} (h : Continuous r) : Continuous (rev r) := h.comp continuous_inv

def tiltChar (p : Nat.Primes) : G p →* ℤ_[p] :=
  (rev (χ p) * (teich p).comp (ω p)) ^ 2

lemma tiltChar_val (g : G p) :
    tiltChar p g = (χ p g⁻¹ * teich p (ω p g))^2 := by
  rw [tiltChar,MonoidHom.pow_apply]
  rfl

lemma tiltChar_red (g : G p) : 𝔯 p (tiltChar p g) = 1 := by
  rw [tiltChar_val,map_pow,map_mul,red_teich]
  change (ω p g⁻¹ * ω p g)^2 = 1
  rw [mul_comm,char_cancel,one_pow]

lemma tiltChar_cont (p : Nat.Primes) : Continuous (tiltChar p) := by
  rw [show ⇑(tiltChar p) = _ from funext tiltChar_val]
  exact ((rev_cont (χ_cont p)).mul
    ((continuous_of_discreteTopology (f := teich p)).comp (ω_cont p))).pow _

private lemma tiltDiv (g : G p) : 𝔭 p ∣ tiltChar p g - 1 :=
  red_dvd (by rw [map_sub,tiltChar_red,map_one,sub_self])

@[no_expose] def bias (p : Nat.Primes) (g : G p) : ℤ_[p] := (tiltDiv g).choose

lemma tilt_eq (g : G p) : tiltChar p g = 1 + 𝔭 p * bias p g := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact (tiltDiv g).choose_spec

lemma p_nonzero (p : Nat.Primes) : 𝔭 p ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero

lemma bias_cont (p : Nat.Primes) : Continuous (bias p) := by
  let f (x : ℤ_[p]) := 1 + 𝔭 p*x
  have cf : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have inj : Injective f := fun _ _ e =>
    mul_left_cancel₀ (p_nonzero p) (add_left_cancel e)
  apply (cf.isClosedEmbedding inj).isInducing.continuous_iff.mpr
  exact (tiltChar_cont p).congr tilt_eq

lemma bias_mul (g h : G p) :
    bias p (g*h) = bias p g + bias p h + 𝔭 p * bias p g * bias p h := by
  apply mul_left_cancel₀ (p_nonzero p)
  apply add_left_cancel (a := 1)
  rw [← tilt_eq,map_mul,tilt_eq,tilt_eq]
  ring

def biasLine (p : Nat.Primes) := fun g => 𝔯 p (bias p g)

lemma bias_wave (hp : 2 < (p : ℕ)) : Wave (biasLine p) := by
  refine ⟨Tip.horizontal (continuous_toZMod.comp (bias_cont p)) (fun g h => ?_),?_⟩
  · unfold biasLine
    rw [bias_mul,map_add,map_add,map_mul,map_mul,red_p,zero_mul,zero_mul,add_zero]
  let t := teich p (2: F p)⁻¹
  let a := 1 + 𝔭 p * t
  have ra : 𝔯 p a = 1 := by unfold a; rw [map_add,map_one,map_mul,red_p,zero_mul,add_zero]
  have ua : IsUnit a := padic_unit_iff.mpr (ra.trans_ne one_ne_zero)
  obtain ⟨g,hg,eg⟩ := cycl_onto_inertia p ua.unit
  have cg : χ p g = a := (congrArg Units.val eg).trans ua.unit_spec
  have og : ω p g = 1 := (congrArg (𝔯 p) cg).trans ra
  refine ⟨g⁻¹, (inertia p).inv_mem hg, ?_⟩
  have e : bias p g⁻¹ = 2*t + 𝔭 p * t^2 := by
    apply mul_left_cancel₀ (p_nonzero p)
    apply add_left_cancel (a := 1)
    rw [← tilt_eq,tiltChar_val,inv_inv,cg,char_inv,og,inv_one,map_one,mul_one]
    unfold a
    ring
  rw [biasLine,e,map_add,map_mul,map_ofNat,red_teich,map_mul,red_p,zero_mul,add_zero,
    mul_inv_cancel₀ (two_ne hp)]

end OAI.NumberTheory.RankCircuits.XL.Pit

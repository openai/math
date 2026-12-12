module
public import OAI.NumberTheory.Transcendence.Exponential.Lens.Basic
public import OAI.NumberTheory.Transcendence.Drive.RSys

/-!
# Residual action through a lens

At a prime where the focus denominator is a unit, if the source extra operators
come from an integral representation, then so do the target operators. Moreover
Betti equivariance holds residually, still with a unit factor.

We apply this to lenses with a vertex as source, carrying (complex-embedded)
p-adic Galois action. If its adelic action is continuous then so is the residual
action on the target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lens

open Groups Drive Matrix Arith.Local

variable {m u R S : Type} [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u]
variable [CommRing R] [CommRing S]

/-- The Betti polynomial pair sends a source operator to a target operator with
a factor. -/
def Sends (B : Pair m (MvPolynomial u ℤ)) (g : GL u R) (h : GL m R) (c : R) : Prop :=
  ∀ x, Along h c (B.map (beval x)) (B.map (beval (g.val *ᵥ x)))

variable {B : Pair m (MvPolynomial u ℤ)} {g g' : GL u R} {h h' : GL m R} {c c' : R}

lemma Sends.mul (a : Sends B g h c) (b : Sends B g' h' c') :
    Sends B (g * g') (h * h') (c * c') := by
  intro x
  rw [Units.val_mul, ← mulVec_mulVec]
  exact (a _).comp (b _)

omit [DecidableEq m] [Fintype m] in
lemma Pair.map_beval_mulVec (B : Pair m (MvPolynomial u ℤ)) (f : R →+* S)
    (g : GL u R) (x : u → R) :
    (B.map (beval (g.val *ᵥ x))).map f =
      B.map (beval ((GeneralLinearGroup.map f g).val *ᵥ (f ∘ x))) := by
  rw [Pair.map_beval]
  exact congrArg (fun y => B.map (beval y)) (funext (f.map_mulVec _ _))

lemma Sends.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c)) :
    Sends B g h c := by
  intro x
  apply Along.of_map f hf
  rw [Pair.map_beval, Pair.map_beval_mulVec]
  exact a _

lemma Sends.map (a : Sends B g h c) (f : R →+* S) (hf : Function.Surjective f) :
    Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, f ∘ x = y := ⟨_, funext fun i => (hf (y i)).choose_spec⟩
  have := (a x).map f
  rw [Pair.map_beval, Pair.map_beval_mulVec] at this
  exact this

lemma Sends.read {x : u → R} (a : Sends B g h c) (hx : Focused (B.map (beval x))) :
    (B.map (beval (g.val *ᵥ x))).N = (c * (B.map (beval x)).d) • h.val := by
  rw [(a x).N, hx.N, Matrix.mul_smul, Matrix.mul_one, smul_smul]

lemma Sends.unique [IsDomain R] {x : u → R} (a : Sends B g h c) (b : Sends B g h' c')
    (hc : c ≠ 0) (hx : Focused (B.map (beval x))) : h = h' ∧ c = c' := by
  obtain rfl : c = c' := mul_right_cancel₀ hx.d ((a x).d.symm.trans (b x).d)
  exact ⟨Units.ext (smul_right_injective _ (mul_ne_zero hc hx.d)
    ((a.read hx).symm.trans (b.read hx))), rfl⟩

section

variable {Γ : Type} [Group Γ]

lemma sends_hom [IsDomain R] (g : Γ →* GL u R) (h : Γ → GL m R)
    {x : u → R} (hx : Focused (B.map (beval x)))
    (hh : ∀ σ, ∃ c : Rˣ, Sends B (g σ) (h σ) c) :
    ∃ (ρ : Γ →* GL m R) (χ : Γ →* Rˣ), (∀ σ, ρ σ = h σ) ∧
      ∀ σ, Sends B (g σ) (ρ σ) (χ σ) := by
  choose c hc using hh
  have mul (σ τ) : h (σ * τ) = h σ * h τ ∧
      (c (σ * τ) : R) = (c σ : R) * c τ :=
    (hc _).unique (by rw [_root_.map_mul]; exact (hc _).mul (hc _)) (Units.ne_zero _) hx
  exact ⟨MonoidHom.mk' h (fun _ _ => (mul _ _).1),
    MonoidHom.mk' c (fun _ _ => Units.ext (mul _ _).2), fun _ => rfl, hc⟩

private lemma lift_hom {M N : Type} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) (h : Γ →* Nˣ)
    (hh : ∀ σ, ∃ x, f x = (h σ).val) :
    ∃ ρ : Γ →* Mˣ, ∀ σ, f (ρ σ).val = (h σ).val := by
  choose x hx using hh
  exact ⟨MonoidHom.toHomUnits {
    toFun := x
    map_one' := hf (by simp [hx])
    map_mul' := fun _ _ => hf (by simp [hx]) }, hx⟩

lemma sends_descend [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    (g : Γ →* GL u R) (h : Γ → GL m S)
    {x : u → R} (hx : Focused (B.map (beval x))) (hu : IsUnit (B.map (beval x)).d)
    (hh : ∀ σ, ∃ c : Sˣ, Sends B (GeneralLinearGroup.map f (g σ)) (h σ) c) :
    ∃ ρ : Γ →* GL m R, (∀ σ, GeneralLinearGroup.map f (ρ σ) = h σ) ∧
      ∀ σ, ∃ c : Rˣ, Sends B (g σ) (ρ σ) c := by
  have hx' := hx.map f (hu.map f).ne_zero
  rw [Pair.map_beval] at hx'
  obtain ⟨r, χ, hr, a⟩ := sends_hom ((GeneralLinearGroup.map f).comp g) h hx' hh
  simp only [MonoidHom.comp_apply] at a
  have liftc (σ) : ∃ t, f t = (χ σ).val := by
    obtain ⟨t, ht⟩ := hu.dvd (a := (B.map (beval ((g σ).val *ᵥ x))).d)
    have eq := (a σ (f ∘ x)).d
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_d, Pair.map_d f, ht,
      _root_.map_mul, mul_comm] at eq
    exact ⟨t, (hu.map f).mul_right_cancel eq⟩
  obtain ⟨c, hc⟩ := lift_hom f.toMonoidHom hf χ liftc
  change ∀ σ, f (c σ).val = _ at hc
  have lifth (σ) : ∃ A : Matrix m m R, A.map f = (r σ).val := by
    let v := c σ * hu.unit
    have eq := (a σ).read hx'
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_N, Pair.map_d, ← hc,
      ← _root_.map_mul] at eq
    refine ⟨v⁻¹.val • (B.map (beval ((g σ).val *ᵥ x))).N, ?_⟩
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), eq, smul_smul, ← _root_.map_mul]
    change f (v⁻¹.val * v.val) • _ = _
    rw [Units.inv_mul, _root_.map_one, one_smul]
  obtain ⟨ρ, hρ⟩ := lift_hom f.mapMatrix.toMonoidHom (Matrix.map_injective hf) r lifth
  have e (σ) : GeneralLinearGroup.map f (ρ σ) = r σ := Units.ext (hρ σ)
  exact ⟨ρ, fun σ => (e σ).trans (hr σ),
    fun σ => ⟨c σ, .of_map f hf (by rw [e, hc]; exact a σ)⟩⟩

end

namespace LensAt

variable {K : IntermediateField ℚ ℂ} {P : Set Nat.Primes}
variable {V : Vertex K u} {A : RSys qbar (↥P × ↥(GK K)) m} {a : u → ℤ}
variable (L : LensAt (V.sys P) A a)

def denom : ℤ := (L.B.map (beval a)).d

lemma denom_ne_zero : L.denom ≠ 0 := L.focus.d

-- Terse specialization to rings where the denominator survives.
lemma focus_cast {R : Type} [CommRing R] (hd : (L.denom : R) ≠ 0) :
    Focused (L.B.map (beval (fun i => (a i : R)))) ∧
    (L.B.map (beval (fun i => (a i : R)))).d = L.denom := by
  change Focused (L.B.map (beval (Int.castRingHom R ∘ a))) ∧
    (L.B.map (beval (Int.castRingHom R ∘ a))).d = _
  rw [← Pair.map_beval]
  exact ⟨L.focus.map _ hd, rfl⟩

lemma sends (p : P) (σ : GK K) :
    ∃ c : ℂˣ, Sends L.B (V.galC p σ) (A.T (p, σ)) c := by
  obtain ⟨c, hc, h⟩ := L.alongT (p, σ)
  exact ⟨Units.mk0 c hc, h⟩

include L in
lemma T_hom (p : P) : ∃ ρ : GK K →* GL m ℂ, ∀ σ, ρ σ = A.T (p, σ) := by
  obtain ⟨ρ, _, h, _⟩ := sends_hom (V.galC p) _
    (L.focus_cast (Int.cast_ne_zero.mpr L.denom_ne_zero)).1 (L.sends p)
  exact ⟨ρ, h⟩

/-- Integral polynomial nonvanishing in the sense of Motion transfers to the
residual action, compatibly with the lens and the mod-p vertex. -/
lemma residual (hv : Continuous V.gal) (p : Nat.Primes) (hp : p ∈ P)
    (hd : (L.denom : ZMod p) ≠ 0) :
    ∃ ρ : GK K →* GL m (ZMod p), IsLocallyConstant ρ ∧
      (∀ σ, ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c) ∧
      ∀ (σ) (g : GL m ℤ_[p.val]), GeneralLinearGroup.map (stdEmbInt _) g = A.T (⟨p, hp⟩, σ) →
      ∀ f : MvPolynomial (m × m) ℤ,
        IsUnit (MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f) →
          MvPolynomial.aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0 := by
  have hu : IsUnit (L.denom : ℤ_[p.val]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]
    exact hd
  obtain ⟨hx, hx'⟩ := L.focus_cast hu.ne_zero
  let g := (GeneralLinearGroup.map (ZHat.proj p)).comp V.gal
  obtain ⟨r, hr, h⟩ := sends_descend (stdEmbInt _) (stdEmbInt_injective _) g
    (fun σ => A.T (⟨p, hp⟩, σ)) hx (hx'.symm ▸ hu) (L.sends ⟨p, hp⟩)
  let ρ := (GeneralLinearGroup.map PadicInt.toZMod).comp r
  have sends (σ) : ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c := by
    obtain ⟨c, hc⟩ := h σ
    have : V.galMod p σ = GeneralLinearGroup.map PadicInt.toZMod (g σ) := by
      ext; exact ZHat.mod_prime p _
    rw [this]
    exact ⟨(c.isUnit.map PadicInt.toZMod).unit, hc.map _ (ZMod.ringHom_surjective _)⟩
  refine ⟨ρ, ?_, sends, ?_⟩
  · have : IsLocallyConstant (V.galMod p) :=
      (IsLocallyConstant.iff_continuous _).mpr (V.continuous_galMod hv p)
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro σ
    filter_upwards [this σ] with τ he
    obtain ⟨c, hc⟩ := sends τ
    obtain ⟨_, hc'⟩ := sends σ
    rw [he] at hc
    exact (hc.unique hc' c.ne_zero (L.focus_cast hd).1).1
  · intro σ x hx f hf
    obtain rfl : x = r σ := Units.ext (Matrix.map_injective (stdEmbInt_injective _)
      (congrArg Units.val (hx.trans (hr σ).symm)))
    have := (hf.map PadicInt.toZMod).ne_zero
    rw [MvPolynomial.map_aeval, show PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p.val]) =
      algebraMap ℤ _ from Subsingleton.elim _ _] at this
    exact this

end LensAt
end OAI.NumberTheory.Transcendence.Exponential.Lens

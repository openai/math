module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ForwardMeridian

/-!
# Elementary calibration lemmas

Splitting Gaussian residues, branching across conjugates, perturbing an equality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

variable {N : ℕ}

/-- Evaluate ±i with a chosen split evaluation. -/
def splitEval (ρ : GaussianInt →+* ZMod N) :
    QuadraticAlgebra (ZMod N) (-1) 0 →+* ZMod N where
  toFun z := z.re + z.im * ρ ⟨0, 1⟩
  map_one' := by change 1+0*_ = 1; simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    have h : ρ ⟨0, 1⟩ * ρ ⟨0, 1⟩ = -1 := by
      rw [← map_mul, ← map_one ρ, ← map_neg]
      rfl
    simp
    linear_combination - x.im * y.im * h

lemma splitEval_eval (ρ : GaussianInt →+* ZMod N) (z : GaussianInt) :
    splitEval ρ ⟨z.re, z.im⟩ = ρ z := by
  change ↑z.re + ↑z.im * ρ _ = _
  rw [← map_intCast ρ, ← map_intCast ρ, ← map_mul, ← map_add]
  congr 1
  ext <;> simp

def splitIso (ρ : GaussianInt →+* ZMod N) (hn : Odd N) :
    QuadraticAlgebra (ZMod N) (-1) 0 ≃+* ZMod N × ZMod N :=
  RingEquiv.ofBijective
    ((splitEval ρ).prod (splitEval (ρ.comp (starRingEnd _)))) <| by
    have : NeZero N := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
    let : Fintype (QuadraticAlgebra (ZMod N) (-1) 0) :=
      Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_, Fintype.card_congr (QuadraticAlgebra.equivProd _ _)⟩
    let i : GaussianInt := ⟨0, 1⟩
    have hi : ρ i * ρ i = -1 := by
      rw [← map_mul, ← map_one ρ, ← map_neg]
      rfl
    intro x y h
    have a : x.re + x.im * ρ i = y.re + y.im * ρ i := congrArg Prod.fst h
    have b : x.re + x.im * ρ (-i) = y.re + y.im * ρ (-i) := congrArg Prod.snd h
    rw [map_neg] at b
    have hu : IsUnit (2 : ZMod N) := by
      simpa using (ZMod.isUnit_iff_coprime 2 N).mpr hn.coprime_two_left
    ext
    · apply hu.mul_left_cancel
      linear_combination a + b
    · apply hu.mul_left_cancel
      linear_combination -(ρ i) * a + ρ i * b + 2*(x.im-y.im)*hi

lemma splitIso_eval (ρ : GaussianInt →+* ZMod N) (hn : Odd N) (z : GaussianInt) :
    splitIso ρ hn ⟨z.re, z.im⟩ = (ρ z, ρ (star z)) :=
  Prod.ext (splitEval_eval ρ z) (splitEval_eval (ρ.comp (starRingEnd _)) z)

/-- On conjugates inside the mask, at most two possible phases.
Transfer this to any allowed tuples determined by phase. -/
lemma branches {K T : Type} [Group K] (H : Subgroup K)
    (hi : H.index = 2) (c : H →* ℂ) (g : K)
    (A : T → Prop) (hA : ∃ t, A t)
    (P : ℂ → T → Prop) (hP : ∀ x, ∀ t, P x t → ∀ s, P x s → t = s) :
    ∃ u : Bool → T, (∀ i, A (u i)) ∧
      ∀ y : H, IsConj y.val g → ∀ t, A t → P (c y) t → t ∈ Set.range u := by
  classical
  have uniq (y z : H) (a b : K)
      (hy : a * g * a⁻¹ = y.val) (hz : b * g * b⁻¹ = z.val)
      (h : a ∈ H ↔ b ∈ H) : c y = c z := by
    let w : H := ⟨a*b⁻¹, by rwa [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]⟩
    have : y = w * z * w⁻¹ := by
      ext
      simp [w, ← hy, ← hz, mul_assoc]
    rw [this, map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
  have each (b : Bool) : ∃ t, A t ∧
      ∀ (y : H) (a : K), a*g*a⁻¹ = y.val → (a ∈ H ↔ b) →
      ∀ s, A s → P (c y) s → t = s := by
    by_cases h : ∃ (y : H) (a : K), a*g*a⁻¹ = y.val ∧ (a ∈ H ↔ b) ∧ ∃ s, A s ∧ P (c y) s
    · obtain ⟨y, a, hy, ha, s, hs, hp⟩ := h
      refine ⟨s, hs, fun z d hz hd t _ ht => hP _ _ hp _ ?_⟩
      rwa [uniq y z a d hy hz (ha.trans hd.symm)]
    · obtain ⟨t, ht⟩ := hA
      exact ⟨t, ht, fun y a hy ha s hs hp => (h ⟨y, a, hy, ha, s, hs, hp⟩).elim⟩
  choose u hu hv using each
  refine ⟨u, hu, fun y hy s hs hp => ?_⟩
  obtain ⟨a, ha⟩ := isConj_iff.mp hy.symm
  exact ⟨decide (a ∈ H), hv _ y a ha (by simp) s hs hp⟩

/-- Transfer exact matching to nearby packets. -/
lemma match_close {x x' y y' a : ℂ} {δ M n : ℝ} (hm : 1 ≤ M) (hn : 0 < n) (hn' : n ≤ M)
    (hd : δ * (2*M^3) ≤ 1) (ha : ‖a‖ ≤ M)
    (hx : ‖x' - x‖ ≤ δ) (hy : ‖y' - y‖ ≤ δ) (h : y = a * x) :
    ‖y' - a * x'‖ ≤ 1 / n^2 := by
  have hd' := (norm_nonneg _).trans hx
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (‖y'-y‖ + ‖a‖ * ‖x'-x‖) * n^2 := by
      gcongr
      rw [show y'-a*x' = y'-y - a*(x'-x) by rw [h]; ring,
        ← norm_mul]
      exact norm_sub_le ..
    _ ≤ (δ + M*δ) * n^2 := by gcongr
    _ ≤ (M*δ+M*δ)*M^2 := by
      gcongr
      nlinarith
    _ = δ * (2*M^3) := by ring
    _ ≤ 1 := hd

open scoped ComplexConjugate

/-- The opposite-frequency coefficient. -/
lemma phase_star {c : ℂ} (hc : ‖c‖ = 1)
    {m : ℤ} {a b : GaussianInt} {r : ℝ}
    (ha : (a : ℂ) = r * c ^ m) (hb : (b : ℂ) = r * c ^ (-m)) :
    star a = b := by
  apply GaussianInt.toComplex_injective
  calc _ = conj (a : ℂ) := by simp
       _ = _ := by rw [ha, hb, map_mul, map_zpow₀, ← Complex.inv_eq_conj hc]; simp

open Angular _root_.NumberField
open scoped Meridian

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] (M : Meridian K)
  {k : ℕ} (hr : N ∣ 5^k)

abbrev Border (M : Meridian K) := (galMask K M.S).toSubgroup

def reduce (hr : N ∣ 5^k) : ℤ_[5] →+* ZMod N :=
  (ZMod.castHom hr _).comp (PadicInt.toZModPow k)

def evaIso (hr : N ∣ 5^k) : Tint N ≃+* ZMod N × ZMod N :=
  splitIso ((reduce hr).comp M.eva) (by
    obtain ⟨a, ha⟩ := hr
    have : Odd (N*a) := by rw [← ha]; exact (by decide : Odd 5).pow
    exact (Nat.odd_mul.mp this).1)

def digit (hr : N ∣ 5^k) (d : ℕ) (m : ℤ) : Border M →* (Tint N)ˣ :=
  let f m := (reduce hr).toMonoidHom.comp ((Units.coeHom _).comp (M.b d m).toMonoidHom)
  let g := (f m).prod (f (-m))
  (((evaIso M hr).symm.toMonoidHom.comp g).comp (galMask.gal K M.S).toMonoidHom).toHomUnits

lemma val_digit (d : ℕ) (m : ℤ) (g : Border M) :
    let s := galMask.gal K M.S g
    (digit M hr d m g).val = (evaIso M hr).symm
      (reduce hr (M.b d m s), reduce hr (M.b d (-m) s)) := rfl

variable [PeriodRings] {M}

lemma digit_calibrate [Stabilizers K] (hM : M.Valid)
    (x : PlacePt K) (v : FinPlace ℚ) (hv : x.rational = v) (h5 : v.p.val ≠ 5)
    (t : Multiplicative ℝ) (ht : 0 ≤ t.toAdd)
    (g : Border M) (hg : (t, g.val) ∈ x.D)
    (d : ℕ) (m : ℤ) (hm : |m| ≤ d) :
    ∃ a : GaussianInt,
      (a : ℂ) = Real.exp (d*t.toAdd)*M.c g ^ m ∧
      reduceTint N a = (digit M hr d m g).val := by
  obtain ⟨a, ha, ea⟩ := hM.compare x v hv h5 t ht g hg d m hm
  obtain ⟨b, hb, eb⟩ := hM.compare x v hv h5 t ht g hg d (-m) (by rwa [abs_neg])
  refine ⟨a, ha, ?_⟩
  apply (evaIso M hr).injective
  rw [val_digit, RingEquiv.apply_symm_apply, ← ea, ← eb, ← phase_star (M.norm _) ha hb]
  exact splitIso_eval _ _ _

variable {d : ℕ} (B : M.Book d)

/-- Additive readout of the residue multiplier at the mask, with arbitrary
fixed translations on either side. -/
lemma digit_read (a b : K) (m : ℤ) (hm : |m| ≤ d) :
    ∃ f : Matrix B.Ix B.Ix (ZMod (5^k)) →+ Tint N,
      ∀ x : K, ∀ h : a*x*b ∈ Border M,
        f (B.rep.red k (GalCompact.gal K x)) = (digit M hr d m ⟨_, h⟩).val := by
  obtain ⟨i, hi⟩ := B.has le_rfl m hm
  obtain ⟨j, hj⟩ := B.has le_rfl (-m) (by rwa [abs_neg])
  let D (i : B.Ix) : Matrix B.Ix B.Ix (ZMod (5^k)) →+ ZMod (5^k) :=
    ⟨⟨fun A => A i i, rfl⟩, fun _ _ => rfl⟩
  let dgt i := (ZMod.castHom hr (ZMod N)).toAddMonoidHom.comp (D i)
  let s := (evaIso M hr).symm.toAddMonoidHom.comp ((dgt i).prod (dgt j))
  let R x := B.rep.red k (GalCompact.gal K x)
  refine ⟨(s.comp (.mulRight (R b))).comp (.mulLeft (R a)), fun x h => ?_⟩
  change s (R a * R x * R b) = _
  dsimp only [R]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, val_digit, ← hi, ← hj]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

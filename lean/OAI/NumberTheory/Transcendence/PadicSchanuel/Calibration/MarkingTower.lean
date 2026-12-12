module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RootsOfUnityOrder
public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationGrid
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.SheetLogarithms

/-!
# Compatible extensions of packet markings

Choose roots at a larger prime-power modulus whose powers recover the
original packet marking.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter

section

variable {L : ℕ}

/-- A choice of long-level markings lifting packet markings. -/
structure Towers {I : Type} {p n : ℕ} [Fact p.Prime]
    {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet C z t tc L} {B : Base P} {A : Preset B}
    {i : I} {w : ℕ} (M : Marks A i (L ^ w)) : Prop where
  le : P.m i ≤ w
  ζ : M.ζ ^ (L ^ (w - P.m i)) = P.ζ i
  r (j) : M.r (.x (.inl (P.sel j))) ^ (L ^ (w - P.m i)) = P.r i j

variable [Fact L.Prime]

private lemma exists_primitiveRoot_pow_eq {ζ : ℂ} {m w : ℕ} (hle : m ≤ w) (hζ : IsPrimitiveRoot ζ (L ^ m)) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ (L ^ w) ∧ ξ ^ (L ^ (w - m)) = ζ := by
  have h := Polylogarithm.spin_primitive (L ^ w)
  by_cases hm : m = 0
  · subst m
    exact ⟨_, h, by simpa only [tsub_zero, h.pow_eq_one, pow_zero, pow_one] using hζ.pow_eq_one.symm⟩
  have e : L ^ w = L ^ (w - m) * L ^ m := by rw [← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨j, -, hj, hj'⟩ := (h.pow (NeZero.pos _) e).isPrimitiveRoot_iff.mp hζ
  exact ⟨_, h.pow_of_coprime j ((hj.of_dvd_right (dvd_pow_self L hm)).pow_right w),
    (pow_right_comm _ _ _).trans hj'⟩

variable {I : Type} {p n : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

lemma exists_marking (A : Preset B) (i : I) (w : ℕ) :
    ∃ M : Marks A i (L ^ w), P.m i ≤ w → Towers M := by
  have pos := NeZero.pos (L ^ w)
  by_cases hle : P.m i ≤ w
  · have lift_r (q : ThetaLimit n) :
        ∃ r : ℂ, r ^ (L ^ w) = A.raw i q ∧
          ∀ j, q = .x (.inl (P.sel j)) → r ^ (L ^ (w - P.m i)) = P.r i j := by
      by_cases hq : ∃ j, q = .x (.inl (P.sel j))
      · obtain ⟨j, rfl⟩ := hq
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (P.r i j) (NeZero.pos (L ^ (w - P.m i)))
        refine ⟨r, ?_, fun k hk => ?_⟩
        · have e : L ^ w = L ^ (w - P.m i) * L ^ P.m i := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [e, pow_mul, hr]
          exact P.r_pow i j
        · obtain rfl := P.sel_inj (Sum.inl.inj (ThetaLimit.x.inj hk))
          exact hr
      · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (A.raw i q) pos
        exact ⟨r, hr, fun j hj => (hq ⟨j, hj⟩).elim⟩
    obtain ⟨ξ, hξ, hξ'⟩ := exists_primitiveRoot_pow_eq hle (P.ζ_prim i)
    choose r hr hr' using lift_r
    exact ⟨⟨ξ, hξ, r, hr⟩, fun _ => ⟨hle, hξ', fun j => hr' _ j rfl⟩⟩
  · choose r hr using fun q => IsAlgClosed.exists_pow_nat_eq (A.raw i q) pos
    exact ⟨⟨_, Polylogarithm.spin_primitive _, r, hr⟩, fun h => (hle h).elim⟩

end

open OAI.NumberTheory.Transcendence.Schanuel
variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

variable [StateSpace.Facts]
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}

lemma exists_eventually_compatible_markings [Fact L.Prime] (A : Preset B) (s : MeasurementStage (P.job d)) :
    ∃ mark : ∀ m, Marks A m (s.rootsOfUnityOrder L m), ∀ᶠ m in D.U, Towers (mark m) := by
  choose mark hmark using fun m => exists_marking A m (MatrixModels.depth L (s.bits m))
  have hr : (1 : ℝ) ≤ s.R := by
    exact_mod_cast (Nat.le_add_left _ _).trans s.R_big
  refine ⟨mark, ?_⟩
  filter_upwards [((D.clock.kpow_rate D.clock.a).const_mul (L : ℝ)).vs
      (s.rootsOfUnityOrder_growth L).hi (by linarith [D.clock.a_lt])] with m hm
  apply hmark
  apply (Nat.pow_le_pow_iff_right (Fact.out (p := L.Prime)).one_lt).mp
  exact_mod_cast (P.m_le m).trans hm.le

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

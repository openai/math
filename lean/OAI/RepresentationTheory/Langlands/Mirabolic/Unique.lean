module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Exceptional


/-!
# Rankin–Selberg trilinear uniqueness
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

abbrev restr (π : SmRep (MGL n K)) (h : m ≤ n) :=
  π.pull ⟨embedUL h, continuous_embedUL h⟩

lemma wh_zero {π : SmRep (MGL n K)} (hπ : WhSmall ψ π)
    {L M} (hl : L ∈ wh ψ π) (hm : M ∈ wh ψ π) {v : π} (hn : L v ≠ 0)
    (hz : M v = 0) (x) : M x = 0 := by
  obtain ⟨c,e⟩ := hπ ⟨L,hl⟩ ⟨M,hm⟩ (by
    intro e
    exact hn (DFunLike.congr_fun (congrArg Subtype.val e) v))
  have f : M = c • L := congrArg Subtype.val e
  rw [f, LinearMap.smul_apply, smul_eq_mul] at hz
  rw [f, (mul_eq_zero.mp hz).resolve_right hn, zero_smul]
  rfl

variable [LocalFld K] [IsUltrametricDist K] {d : ℕ}

variable (π : SmRep (MGL n K)) (τ : SmRep (MGL m K))

structure Good (ψ : AddCharacter K) (h : m+d=n) (s : ℂ)
    (T : π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K) : Prop where
  equiv : TriEquivariant (restr π (by omega)) τ s T
  low (u : unip d K) (v w φ) :
    T (π.ρ (lowUnip h u).val v) w φ = ψ (simpleSum u.val) * T v w φ
  rad (hd : 0 < d) (X) (v w φ) :
    T (π.ρ (rad₂ m d h X) v) w φ =
      T v w (testMul _ (wave_lc ψ (Multiplicative.ofAdd (fun i => X i ⟨0,hd⟩))) φ)

variable {π τ} {s : ℂ} {h : m+d=n}

lemma from_raw {B} (hb : IsRS ψ h π τ s B) :
    ∃ T, Good π τ ψ h s T ∧ ∀ v w φ, T v w φ = B v w φ.val := by
  let T : π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K := {
    toFun v := {
      toFun w := {
        toFun φ := B v w φ.val
        map_add' φ η := hb.add_test (tests_sb φ) (tests_sb η) v w
        map_smul' c φ := hb.smul_test (tests_sb φ) c v w }
      map_add' _ _ := LinearMap.ext fun φ => hb.add_right (tests_sb φ) _ _ _
      map_smul' _ _ := LinearMap.ext fun φ => hb.smul_right (tests_sb φ) _ _ _ }
    map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun φ => hb.add_left (tests_sb φ) ..
    map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun φ => hb.smul_left (tests_sb φ) .. }
  exact ⟨T, {
    equiv := fun g v w φ => hb.equiv (tests_sb φ) g v w
    low := fun u v w φ => hb.unip (tests_sb φ) u.property v w
    rad := fun hd X v w φ => hb.rad hd (tests_sb φ) X v w
  }, fun _ _ _ => rfl⟩

variable {T S : π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K}

lemma Good.sub (ht : Good π τ ψ h s T) (hs : Good π τ ψ h s S) (c : ℂ) :
    Good π τ ψ h s (T - c • S) where
  equiv g v w φ := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [ht.equiv, hs.equiv]; ring
  low u v w φ := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [ht.low, hs.low]; ring
  rad hd X v w φ := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
    rw [ht.rad hd, hs.rad hd]

omit [LocalFld K] [IsUltrametricDist K] in
lemma rad_last (L : π →ₗ[ℂ] ℂ) : Rad (res π) n L := by
  intro b e X v
  obtain rfl : b = 0 := by omega
  change L (π.ρ (rad₂ n 0 e X) v) = _
  rw [show X = 0 by ext i j; exact Fin.elim0 j, rad₂_zero, π.ρ_one]

variable [Geometry K]

lemma Good.stage [SimpleRad K] (ht : Good π τ ψ h s T) (hm : 0 < m) :
    Stage (res π) (res τ) ψ (by omega : m ≤ n) le_rfl (s+1) (descend T) where
  equiv p v w := by rw [mirP_self]; exact ht.equiv.equiv p.property v w
  right _ := tailWh_self ..
  left w := by
    by_cases hd : 0 < d
    · intro u hu v
      change descend T (π.ρ u.val v) w = _ * descend T v w
      obtain ⟨X,t,rfl⟩ := hu.split h
      have hr v : descend T (π.ρ (radUnip h X).val v) w =
          ψ (simpleSum (radUnip h X).val) * descend T v w := by
        rw [show simpleSum (radUnip h X).val = _ from SimpleRad.simple h hm hd X]
        exact descend_at T (wave_lc ψ (Multiplicative.ofAdd _)) (ht.rad hd X v w)
      have hl : simpleSum (lowUnip h t).val = simpleSum t.val := by
        rw [show simpleSum (lowUnip h t).val = _ from simpleSum_block₂ h (1,t.val)]
        simp [simpleSum_one]
      rw [Subgroup.coe_mul, π.ρ_mul, hr, AtRow.const (descend_at T) (ht.low t v w),
        simpleSum_mul (radUnip h X).property (lowUnip h t).property, hl,
        ψ.map_add, Circle.coe_mul, mul_assoc]
    · obtain rfl : m = n := by omega
      exact tailWh_self ..

lemma Good.kernel (ht : Good π τ ψ h s T) (hne : T ≠ 0) (hz : descend T = 0) :
    JacPair π τ h (Nat.add_zero m) (s+(m+1)) := by
  obtain ⟨B,hb,a,e⟩ := ht.equiv.terminal hz hne
  refine jacPair_of_terminal _ _ _ (π := π) (τ := τ) hb ?_ (fun v => rad_last _) ?_
  · by_cases hd : 0 < d
    · intro w d' h' X v
      obtain rfl : d' = d := by omega
      change B _ _ = B _ _
      simpa [wave] using! a (wave_lc ψ _) (ht.rad hd X v w)
    · obtain rfl : m = n := by omega
      exact fun w => rad_last _
  · intro g v w
    rw [embedUL_refl, add_sub_cancel_right]
    exact e g v w

variable [SimpleRad K]

lemma uniqueGood (hm : 0 < m) (hψ : ψ ≠ 1)
    (hπ : WhSmall ψ π) (hτ : WhSmall ψ⁻¹ τ)
    (no : ∀ a b c (e : a+b=n) (d : a+c=m), 0 < a →
      ¬ JacPair π τ e d (s+(m+1)))
    (ht : Good π τ ψ h s T) (hs : Good π τ ψ h s S) (hne : T ≠ 0) :
    ∃ c : ℂ, S = c • T := by
  let z := s+(m+1)
  have hmn : m ≤ n := by omega
  have hn := le_trans hm hmn
  obtain ⟨P,hP⟩ := stage_reduction (π := res π) (τ := res τ) hψ z hm hmn le_rfl (by
    intro j hj _ h k B hb
    by_contra ne
    exact no _ _ _ (Nat.add_sub_of_le h.le) (Nat.add_sub_of_le k.le) hj
      (jacPair_of_terminal _ _ _ ne hb.left hb.right hb.equiv))
  let Q : (π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K) →ₗ[ℂ] π →ₗ[ℂ] τ →ₗ[ℂ] ℂ := P.comp descend
  have hQ U (hu : Good π τ ψ h s U) :
      Stage (res π) (res τ) ψ hn hm (z-1) (Q U) ∧ (U ≠ 0 → Q U ≠ 0) := by
    obtain ⟨a,b⟩ := hP (descend U) (by rw [show z-m=s+1 by unfold z; ring]; exact hu.stage hm)
    exact ⟨a, fun ne => b fun hz => no _ _ _ _ _ hm (hu.kernel ne hz)⟩
  obtain ⟨t,ne⟩ := hQ T ht
  obtain ⟨v,w,hvw⟩ : ∃ v w, Q T v w ≠ 0 :=
    by_contra fun f => ne hne (by ext v w; exact by_contra fun c => f ⟨v,w,c⟩)
  let c := Q S v w / Q T v w
  refine ⟨c, sub_eq_zero.mp ?_⟩
  obtain ⟨u,hne⟩ := hQ _ (hs.sub ht c)
  have hz : Q (S-c • T) v w = 0 := by
    rw [map_sub Q, map_smul Q]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hvw).symm
  by_contra neq
  apply hne neq
  ext x y
  exact wh_zero hπ (wh_of_tail (t.left w)) (wh_of_tail (u.left y)) hvw
    (wh_zero hτ (wh_of_tail (t.right v)) (wh_of_tail (u.right v)) hvw hz y) x

open Filter

public lemma rs_unique (h : m+d=n) (hm : 0 < m) (hψ : ψ ≠ 1)
    (hπ : WhSmall ψ π) (hτ : WhSmall ψ⁻¹ τ)
    (eπ : FiniteExps π) (eτ : FiniteExps τ) :
    ∀ᶠ s : ℂ in cocountable,
      ∀ ⦃B B'⦄, IsRS ψ h π τ s B → IsRS ψ h π τ s B' →
      (∃ Φ, IsLocalSB Φ ∧ ∃ v w, B v w Φ ≠ 0) →
      ∃ c : ℂ, ∀ ⦃Φ⦄, IsLocalSB Φ → ∀ v w, B' v w Φ = c * B v w Φ := by
  filter_upwards [eventually_noJac eπ eτ] with s no
  rintro B B' hb hb' ⟨Φ,hΦ,v,w,n⟩
  obtain ⟨T,ht,et⟩ := from_raw hb
  obtain ⟨S,hs,es⟩ := from_raw hb'
  have hn : T ≠ 0 := by
    intro hzero
    exact n ((et v w ⟨Φ,mem_tests hΦ⟩).symm.trans (by simp [hzero]))
  obtain ⟨c,rfl⟩ := uniqueGood hm hψ hπ hτ no ht hs hn
  refine ⟨c, fun Φ hΦ v w => ?_⟩
  let φ : tests m K := ⟨Φ,mem_tests hΦ⟩
  exact (es v w φ).symm.trans (congrArg (c * ·) (et v w φ))

end OAI.RepresentationTheory.Langlands.Mirabolic

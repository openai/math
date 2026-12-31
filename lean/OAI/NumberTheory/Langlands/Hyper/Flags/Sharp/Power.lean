module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Total
public import OAI.NumberTheory.Langlands.Hyper.Poly

/-!
# Sharpness: injectivity can fail in degree 2N

col:sharp. Multiplication by X raises simplicial filtration on cohomology, since
on each nonempty cell X is exact. We do this calculation directly on cochains
(in the cone presentation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

namespace Sharp

variable (k : Type) [Field k]

/-- Scalars in degree zero. -/
abbrev ground : Signed k k where
  toGrade := .pure k k 0
  homog_one := Grade.homog_pure
  mult t x y := by simp
  comm _ _ := by simp [Grade.bend, mul_comm]

abbrev line := Grade.pure k k 1

abbrev B := Poly (ground k) k

abbrev X : B k := Poly.X (ground k) 1

variable [CharZero k]

abbrev poly : DGA k (B k) := (Poly.signed (ground k) k).dga

lemma bounds :
    (ground k).From 0 ∧ (poly k).From 0 ∧ (line k).From 1 :=
  ⟨Grade.from_pure _, Poly.from_zero _ _ (Grade.from_pure _), Grade.from_pure _⟩

/-- The rule sending the generator to X. -/
def attach : Attach (poly k) (line k) where
  d := Poly.X (ground k)
  degree t x := by
    rw [show (line k).scale t x = _ from Grade.pure_scale 1 _ _, map_smul, ← mul_smul,
      ← zpow_add₀ t.ne_zero]
    exact Poly.homog _ _ t
  closed _ := rfl

abbrev rule (_ : ℕ) := attach k

lemma X_ne (n : ℕ) : X k ^ n ≠ 0 :=
  fun h => Poly.not_nilpotent (ground k) (.id _ _) (one_ne_zero (α := k)) ⟨n, h⟩

lemma X_hom : (poly k).Homog 2 (X k) := Poly.homog _ _

lemma X_pow_hom (n : ℕ) : (poly k).Homog (2*n) (X k ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact (poly k).homog_one
  | succ _ ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact (poly k).homog_mul ih (X_hom k)

abbrev A := W (poly k) (line k)

abbrev const := ι (poly k) (line k) (X k)

lemma const_val (I) : Value I 2 (const k) := .base (X_hom k)

lemma const_d (r : ℕ → Attach (poly k) (line k)) : d r (const k) = 0 := by
  rw [const, d_ι, show (poly k).d (X k) = 0 from rfl, map_zero]

lemma d_times (r : ℕ → Attach (poly k) (line k)) (x) :
    d r (const k * x) = const k * d r x := by
  rw [d_mul, const_d, zero_mul, zero_add, (const_val k ∅).hom.par,
    show sgn k 2 = 1 by simpa using sgn_two_mul (k := k) 1, one_smul]

lemma D_times (f : Cochain (A k)) (s) :
    D (rule k) (fun t => const k * f t) s = const k * D (rule k) f s := by
  have e : δ (fun t => const k * f t) s = const k * δ f s :=
    δ_map (Algebra.lmul k (A k) (const k)) f
  rw [D, D, e, d_times, mul_add, mul_smul_comm]

variable {k}

lemma raise (J : Face) (n : ℕ) (z : Cochain (A k)) (hz : Total J (2*n) z)
    (cz : Closed (rule k) J z) (van : ∀ s, On J s → len s ≤ n → z s = 0) :
    ∃ w, Total J (2*n+1) w ∧ w [] = 0 ∧
      ∀ s, On J s → len s ≤ (n:ℤ)+1 → D (rule k) w s = const k * z s := by
  -- On small cells z has closed value; use an available generator.
  have small (s) (hs : On J s) (l : len s ≤ (n:ℤ)+1) :
      d (rule k) (z s) = 0 := by
    have e : δ z s = 0 := δ_vanish fun _ ts _ => van _ (hs.shrink ts) (by omega)
    have h := cz s hs
    rw [D, e, zero_add] at h
    rw [← Grade.sgn_sgn (k := k) (len s - 1) (d (rule k) (z s)), h, smul_zero]
  classical
  let i := fun s => if h : (carrier s).Nonempty then h.choose else 0
  let w := fun s =>
    sgn k (len s - 1) • (u (poly k) (line k) (i s) 1 * z s)
  have vw s (hs : On J s) (l : len s ≤ n) : w s = 0 := by
    dsimp only [w]
    rw [van s hs l, mul_zero, smul_zero]
  have e := vw [] Cell.nil (by rw [len_nil]; omega)
  refine ⟨w, fun s hs => ?_, e, fun s hs l => ?_⟩
  · by_cases ne : s = []
    · rw [ne, e]
      exact .zero
    have hi : i s ∈ carrier s := by
      have h := hs.carrier_ne ne
      dsimp only [i]
      rw [dite_eq_left h]
      exact h.choose_spec
    rw [show 2*(n:ℤ)+1+1-len s = 1 + (2*n+1-len s) by omega]
    exact ((Value.gen Grade.homog_pure hi).mul (hz s hs)).smul _
  · have h : δ w s = 0 := δ_vanish fun _ ts _ => vw _ (hs.shrink ts) (by omega)
    rw [D, h, zero_add]
    dsimp only [w]
    rw [map_smul, Grade.sgn_sgn, d_mul, d_u, small s hs l, mul_zero, add_zero]
    rfl

variable (k)

lemma power (J : Face) (n : ℕ) :
    ∃ f : Cochain (A k), Total J (2*n-1) f ∧
      f [] = ι (poly k) (line k) (X k ^ n) ∧
      ∀ s, On J s → len s ≤ n → D (rule k) f s = 0 := by
  induction n with
  | zero =>
    refine ⟨_, Total.root' (X_pow_hom k 0) rfl, root_nil .., fun s _ l => ?_⟩
    have e : s = [] := by simpa [len] using l
    rw [e, D_root_eq _ rfl, edge_nil]
  | succ n ih =>
    obtain ⟨f, hf, e, van⟩ := ih
    have hz := hf.diff (rule k)
    rw [sub_add_cancel] at hz
    obtain ⟨w, hw, ew, dw⟩ := raise J n _ hz (fun _ _ => by rw [D_D]; rfl) van
    have hm : Total J (2*n+1) (fun s => const k * f s) := fun s hs => by
      rw [show 2*(n:ℤ)+1+1-len s = 2+(2*n-1+1-len s) by omega]
      exact (const_val k _).mul (hf s hs)
    rw [Nat.cast_succ, show 2*((n:ℤ)+1)-1 = 2*n+1 by omega]
    refine ⟨_, hm.sub hw, ?_, fun s hs l => ?_⟩
    · rw [Pi.sub_apply, e, ew, sub_zero, pow_succ', map_mul]
    · rw [D_sub, Pi.sub_apply, dw s hs l, D_times, sub_self]

/-- The class of X^N dies. -/
theorem power_boundary (J : Face) :
    Boundary (rule k) J (2*J.card) (edge (poly k) (line k) (X k ^ J.card)) := by
  obtain ⟨f, hf, e, van⟩ := power k J J.card
  exact (edge_boundary_iff (X_pow_hom k _) rfl).mpr
    ⟨f, hf, fun s hs => van s hs (On.length hs), e⟩

theorem not_mono (J : Face) :
    ¬ Mono (rule k) J (2*J.card) := by
  intro h
  obtain ⟨_, _, e⟩ := h _ (X_pow_hom k _) rfl (power_boundary k J)
  exact X_ne k J.card e.symm

end Sharp
end OAI.NumberTheory.Langlands.Hyper.Flags

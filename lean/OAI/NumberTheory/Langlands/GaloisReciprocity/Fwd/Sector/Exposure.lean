module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Cloudlet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ruler.Typical
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TangentLens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Typical accuracy

Arrange empirical accuracy along one common subsequence, on all
ordinary lenses and the horizon, in a typical layer limit. For lenses,
reduce to countably many source boxes.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {s : Signal} {L : ℝ}
    {B C : Box L} {p : Nat.Primes} {d : ℝ} {j : ℤ} {q : Probe L}
variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
variable {w : Paint r Trial} {T : Layer A → ℕ → SlotTape R L Trial} {c : r.Config}


section
variable {t : SlotTape R L Trial} {U : Set Nat.Primes} {σ : Measure Trial}
    (h : t.Reads U p j B C d) {D : Box L} (hle : D ≤ B)
include h hle

private theorem shrink : t.Reads U p j D C d := by
  have age : D.age ≤ B.age := hle.2
  have sb : shifted p j D.band ≤ shifted p j B.band := by
    simpa [shifted, FBand.le_iff] using hle.1
  refine ⟨⟨sb.trans h.band,age.trans_lt h.age,h.pos,h.le.trans ?_⟩,h.mem,
    (mass_mono hle).trans_lt h.src, h.tgt⟩
  have low {x y : FBand L} (l : x ≤ y) : y.lower ≤ x.lower :=
    Real.exp_le_exp.mpr l.1
  unfold aperture
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (min_le_min (low hle.1) (low sb))
    (le_min B.band.lower_pos.le (shifted p j B.band).lower_pos.le)
    (sub_nonneg.mpr (age.trans h.age.le))) (logPrime_pos p).le

private theorem enlarge (v : t.Valid P U σ) (pl : P.ValidOn U)
    {E} (m : MeasurableSet E) {ε} (pos : 0 < ε)
    (near : B.mass - B.mass*(ε/2) ≤ D.mass)
    (small : (t.lensPair P p d D C).law.real E ≤ ε/2) :
    (t.lensPair P p d B C).law.real E ≤ ε := by
  have := pl.spec h.mem
  have s := shrink h hle
  have := v.lensPair_prob h
  have := v.lensPair_prob s
  have dom := rk_mono (v.lensPair_mono s h hle le_rfl Eᶜ)

  rw [v.lensPair_rk_cell s m.compl,v.lensPair_rk_cell h m.compl,
    pl.weight h.mem,one_mul,mul_assoc,mul_assoc d,mul_le_mul_iff_right₀ h.pos,
    mul_assoc,mul_assoc,mul_le_mul_iff_right₀ v.mult_pos,
    measureReal_compl m,measureReal_compl m,probReal_univ,probReal_univ] at dom
  apply (mul_le_mul_iff_right₀ B.mass_pos).mp
  linarith only [dom,near,mul_le_mul_of_nonneg_left small D.mass_pos.le,
    mul_le_mul_of_nonneg_right (mass_mono hle) pos.le]

end

structure Exposure (P : PrimePlaces R) (s : Signal)
    (T : Layer A → ℕ → SlotTape R L Trial) {k : ℕ} (τ : Layer A → Measure (Outcome k))
    (c : r.Config) (f : ℕ → ℕ) : Prop where
  tends : Tendsto f atTop atTop
  sky : ∀ ε > 0, ∀ᶠ b in atTop, ∀ᶠ l in c.layers, (τ l).real (bad k (f b) ε) ≤ ε
  lens (n p j B C d) : (∀ l, (T l n).Reads s.good p j B C d) →
    ∀ ε > 0, ∀ᶠ b in atTop, ∀ᶠ l in c.layers,
      ((T l n).lensPair P p d B C).law.real (error (f b) (s.rho p j) ε) ≤ ε

private def Frame (P : PrimePlaces R) (s : Signal)
    (T : Layer A → ℕ → SlotTape R L Trial)
    (n : ℕ) (p : Nat.Primes) (j : ℤ) (B : Box L) (ε : ℝ) (m : ℕ) (l : Layer A) : Prop :=
  ∀ C d, (∀ x, (T x n).Reads s.good p j B C d) →
    ((T l n).lensPair P p d B C).law.real (error m (s.rho p j) ε) ≤ ε

variable [R.Excess] [R.IsDense]


private theorem frame (v : Layered s P w q T) (pl : P.ValidOn s.good)
    (n p j B ε) (hp : 0 < ε) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ m in atTop, r.Most (Frame P s T n p j B ε m) b := by
  by_cases e : ∃ C d, ∀ l, (T l n).Reads s.good p j B C d
  swap
  · exact .of_forall fun _ => (Ruler.most_all fun _ => trivial).mono
      (fun _ _ C d h => (e ⟨C,d,h⟩).elim) hb.le
  obtain ⟨C,d,h⟩ := e
  filter_upwards [(v.quota n).accurate _ _ _ _ _ h _ (lt_min hp (mul_pos hp hb))]
    with m bud
  refine bud.most hp (fun _ => measureReal_nonneg) ?_ (min_le_right ..)
  intro l lt C' d' h'
  have := pl.spec (h l).mem
  have z := (v.tower l).valid n
  have := z.lensPair_prob (h l)
  rw [z.lensPair_law_eq (h' l) (h l)]
  refine le_trans ?_ lt.le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro _ hε
  simp only [error,mem_ofPred_eq] at hε ⊢
  exact (min_le_left ..).trans_lt hε

theorem exposing {k} {τ : Layer A → Measure (Outcome k)}
    (g : Scenes s w τ) (v : Layered s P w q T) (pl : P.ValidOn s.good) :
    ∀ᶠ c in r.choices, ∃ f, Exposure P s T τ c f := by
  let H := {x : ℚ // (0:ℝ) < x}
  let I := H ⊕ (ℕ × Nat.Primes × ℤ × {B : Box L // RatBox B} × H)
  have : Countable {B : Box L // RatBox B} := (countable_ratBox (L := L)).to_subtype

  let J : I → ℕ → Layer A → Prop
    | .inl ε, m, l => (τ l).real (bad k m ε.val) ≤ ε.val
    | .inr (n,p,j,B,ε), m, l => Frame P s T n p j B.val ε.val m l
  have : ∀ l, IsProbabilityMeasure (τ l) := by
    obtain ⟨_,_,e⟩ := g.scene
    exact fun l => (e l).prob
  have ok (i : I) (b) (hb : 0 < b) : ∀ᶠ m in atTop, r.Most (J i m) b := by
    rcases i with ε|⟨n,p,j,B,ε⟩
    · filter_upwards [g.accurate _ (lt_min ε.property (mul_pos ε.property hb))]
        with m bud
      refine bud.most ε.property (fun _ => measureReal_nonneg)
        (fun l lt => ?_) (min_le_right ..)
      refine le_trans ?_ lt.le
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro _ z
      simp only [bad,error,mem_ofPred_eq] at z ⊢
      exact (min_le_left ..).trans_lt z
    · exact frame v pl n p j B.val _ ε.property b hb
  rw [Ruler.eventually_iff]
  refine (Ruler.almost_subsequence (fun i b hb =>
    (ok i b hb).mono fun _ h => h.typical)).mono ?_
  rintro c ⟨f,t,e⟩
  refine ⟨f,t,fun ε hp => ?_,?_⟩
  · obtain ⟨x,a,b⟩ := exists_rat_btwn hp
    filter_upwards [e (.inl ⟨x,a⟩)] with m g
    filter_upwards [g] with l z
    refine le_trans ?_ (le_trans z b.le)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun _ h => b.trans h

  · intro n p j B C d h ε hp
    obtain ⟨D,le,rat,lt⟩ := exists_ratBox_le B
      (sub_lt_self _ (mul_pos B.mass_pos (half_pos hp)))
    obtain ⟨x,a,b⟩ := exists_rat_btwn (half_pos hp)
    filter_upwards [e (.inr (n,p,j,⟨D,rat⟩,⟨x,a⟩))] with m g
    filter_upwards [g] with l z
    have h' k := shrink (h k) le
    have := pl.spec (h l).mem
    have := ((v.tower l).valid n).lensPair_prob (h' l)
    refine enlarge (h l) le ((v.tower l).valid n) pl (isOpen_error ..).measurableSet hp lt.le
      (le_trans ?_ ((z C d h').trans b.le))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun _ g => b.trans ((half_lt_self hp).trans g)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

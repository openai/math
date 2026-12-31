module

public import OAI.NumberTheory.Langlands.RS.WeakFE.WeakAPI
public import OAI.NumberTheory.Langlands.RS.PacketRoots
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-! Reduction to the two balanced constructions. -/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open Extensions

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}

def cuspDatum (π : UCusp F n) (τ : UCusp F m) : Datum F :=
  ⟨π.pair τ, (π.pair τ).bar, fun v => pairGamma (π.loc v) (τ.loc v)⟩

variable (F)

/-- Pair with a second cusp, same rank or one lower. -/
def BaseCase : Prop :=
  ∀ (b : Balanced) (m) [NeZero m] (π : UCusp F (b.rank m)) (τ : UCusp F m),
    (cuspDatum π τ).Good ∧
      (b = .equal → ∀ t : ℝ, 0 < t →
        -1 ≤ (π.pair τ).L.ord t ∧
        ((π.pair τ).L.ord t < 0 → t = 1 ∧ ∃ h : m = b.rank m, π = h ▸ τ.dual))

/-- Pair with an Eisenstein series instead. -/
def Padding : Prop :=
  ∀ (b : Balanced) (p q) [NeZero p] [NeZero q]
    (π : UCusp F (b.rank (p+q))) (τ : UCusp F p) (σ : UCusp F q),
    ∀ (s : ℂ) (r : ℝ), ∃ x y : ℂ,
      let D := (cuspDatum π τ).translate x * (cuspDatum π σ).translate y
      D.Good ∧
        (b = .equal → 0 ≤ D.fwd.L.ord (s-x) ∧ r < (s-x+y).re)

structure FactorRules : Prop where
  pair_comm {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    π.pair τ = τ.pair π
  roots {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) (v : FinPlace F)
    (hp : (π.loc (.finite v)).Spherical)
    (ht : (τ.loc (.finite v)).Spherical) :
    (π.pair τ).roots v = (satakeSeq π.loc v).tensor (satakeSeq τ.loc v)
  comm {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) (v : Place F) :
    pairGamma (π.loc v) (τ.loc v) = pairGamma (τ.loc v) (π.loc v)
  ratio {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) (v : FinPlace F)
    (hp : (π.loc (.finite v)).Spherical)
    (ht : (τ.loc (.finite v)).Spherical)
    (hd : (stdCharacter (Place.finite v).Comp).conductor = 0) :
    let A := (π.loc (.finite v)).satake.tensor (τ.loc (.finite v)).satake
    pairGamma (π.loc (.finite v)) (τ.loc (.finite v)) =
      (MerUnits.ofRoots v.q (A.map conj)).reflect 1 / MerUnits.ofRoots v.q A

variable {F}
  (hr : FactorRules F)

include hr

theorem cuspDatum_withRoots [Satake.Law]
    [NeZero n] [NeZero m] {π : UCusp F n} {τ : UCusp F m}
    (hp : π.loc.SphericalAE) (ht : τ.loc.SphericalAE) :
    (cuspDatum π τ).WithRoots (satakeSeq π.loc) (satakeSeq τ.loc) :=
  .of_spherical hp ht ((hp.and ht).mono fun v h => hr.roots _ _ v h.1 h.2) rfl

theorem cuspDatum_comm
    [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    cuspDatum π τ = cuspDatum τ π := by
  simp only [cuspDatum, hr.pair_comm π τ, hr.comm π τ]

variable (hne : ∀ n, 0 < n → Nonempty (UCusp F n)) (hb : BaseCase F) (hp : Padding F)
include hne hb hp

private theorem all_good
    [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    (cuspDatum π τ).Good := by
  have h (n m) (hm : 0 < m) (hmn : m ≤ n) (π : UCusp F n) (τ : UCusp F m) :
      (cuspDatum π τ).Good := by
    refine zigzag cuspDatum hne ?_ ?_ n m hm hmn π τ
    · intro b m hm
      have : NeZero m := ⟨hm.ne'⟩
      exact fun π τ => (hb b m π τ).1
    · intro b p q hp' hq'
      have : NeZero p := ⟨hp'.ne'⟩
      have : NeZero q := ⟨hq'.ne'⟩
      intro π τ σ
      obtain ⟨x,y,h⟩ := hp b p q π τ σ 0 0
      exact ⟨_, _, h.1⟩
  rcases le_total m n with hmn|hnm
  · exact h _ _ (NeZero.pos _) hmn π τ
  · rw [cuspDatum_comm hr]
    exact h _ _ (NeZero.pos _) hnm τ π

/-- Weak FE from the two constructions. -/
theorem weak_of_cases : WeakFE F where
  eqn π τ S hs D E hd he := by
    have hd' v (hv : v ∉ S) : (cuspDatum π τ).fwd.roots v = D.roots v := by
      obtain ⟨h1,h2,_⟩ := hs v hv
      rw [hd v hv]
      exact hr.roots _ _ _ h1 h2
    let B : Datum F := ⟨D, E, (cuspDatum π τ).gamma⟩
    have h : B.Good := by
      refine (all_good hr hne hb hp π τ).congr ?_ ?_ rfl
      · exact S.eventually_cofinite_notMem.mono hd'
      · filter_upwards [S.eventually_cofinite_notMem] with v hv
        change ((cuspDatum π τ).fwd.roots v).map conj = E.roots v
        rw [hd' v hv, he v hv]
    refine ⟨h.fwd, h.bwd, (h.at_good S ?_).eqn⟩
    intro v hv
    obtain ⟨h1,h2,h3⟩ := hs v hv
    change _ = (MerUnits.ofRoots v.q (E.roots v)).reflect 1 / MerUnits.ofRoots v.q (D.roots v)
    rw [he v hv, hd v hv]
    exact hr.ratio π τ v h1 h2 h3

private theorem regular [NeZero n] [NeZero m] (hmn : m < n)
    (π : UCusp F n) (τ : UCusp F m) (s : ℂ) :
    0 ≤ (π.pair τ).L.ord s := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have : NeZero q := ⟨by omega⟩
  obtain ⟨σ⟩ := hne q (by omega)
  have c : (π.pair τ).HasContinuation := (all_good hr hne hb hp π τ).fwd
  have d : (π.pair σ).HasContinuation := (all_good hr hne hb hp π σ).fwd
  obtain ⟨a,ha⟩ := d.exists_growth
  obtain ⟨x,y,h⟩ := hp .equal m q π τ σ s (a+1)
  obtain ⟨h₁,h₂⟩ := h.2 rfl
  change 0 ≤ ((π.pair τ).translate x * (π.pair σ).translate y).L.ord (s-x) at h₁
  rwa [(c.translate x).L_mul (d.translate y), c.L_translate, d.L_translate, MerUnits.ord_mul,
    MerUnits.ord_translate, MerUnits.ord_translate, sub_add_cancel, d.ord_L ha h₂, add_zero] at h₁


/-- Upper pole bounds from the two constructions. -/
theorem upper_of_cases : FiniteUpper F where
  law {n m} _ _ π τ := {
    continuation := (all_good hr hne hb hp π τ).fwd
    roots := hr.roots π τ
    bound := by
      intro t ht
      by_cases he : m = n
      · subst n
        obtain ⟨hs,h⟩ := (hb .equal m π τ).2 rfl t ht
        split
        · exact hs
        · exact le_of_not_gt (mt h ‹_›)
      rw [ite_eq_right (fun h => he h.2.choose)]
      rcases lt_or_gt_of_ne he with h|h
      · exact regular hr hne hb hp h π τ t
      · rw [hr.pair_comm]
        exact regular hr hne hb hp h τ π t
  }

end OAI.NumberTheory.Langlands.RS

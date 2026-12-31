module

public import OAI.NumberTheory.Langlands.AutoFamily.FamilyBasic
public import OAI.NumberTheory.Langlands.RS.WeakAlgebra
public import OAI.NumberTheory.Langlands.SatakeLaw
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.EpsilonFactors

/-! Euler root arithmetic for padding. -/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open Extensions

variable {F : Type} [Field F] [NumberField F]

abbrev RootSeq (F : Type) [Field F] [NumberField F] :=
  FinPlace F → Multiset ℂ

def shifted (A : RootSeq F) (z : ℂ) : RootSeq F :=
  fun v => (A v).map ((v.q : ℂ) ^ (-z) * ·)

namespace Datum

structure WithRoots (D : Datum F) (A B : RootSeq F) : Prop where
  growth : ∀ᶠ S in atTop, (∃ a, (D.fwd.omit S).HasGrowth a) ∧ ∃ a, (D.bwd.omit S).HasGrowth a
  tensor : ∀ᶠ v in cofinite,
    D.fwd.roots v = (A v).tensor (B v) ∧ D.bwd.roots v = (D.fwd.roots v).map (·⁻¹)

variable {D E : Datum F} {A B C : RootSeq F}

theorem WithRoots.tensorInv (h : D.WithRoots A B) :
    ∀ᶠ v in cofinite,
      D.bwd.roots v = ((A v).map (·⁻¹)).tensor ((B v).map (·⁻¹)) := by
  filter_upwards [h.tensor] with v hv
  rw [hv.2, hv.1]
  exact Multiset.map_tensor _ _ _ mul_inv

theorem WithRoots.mul (h : D.WithRoots A B) (h' : E.WithRoots A C) :
    (D * E).WithRoots A (B + C) where
  growth := by
    filter_upwards [h.growth, h'.growth]
    rintro S ⟨⟨_,ha⟩,_,hb⟩ ⟨⟨_,hc⟩,_,hd⟩
    change (∃ a, ((D.fwd * E.fwd).omit S).HasGrowth a) ∧
      ∃ a, ((D.bwd * E.bwd).omit S).HasGrowth a
    rw [EulerData.omit_mul, EulerData.omit_mul]
    exact ⟨⟨_,ha.mul_max hc⟩,_,hb.mul_max hd⟩
  tensor := by
    filter_upwards [h.tensor, h'.tensor] with v hv hv'
    constructor
    · rw [Pi.add_apply, Multiset.tensor_add, ← hv.1, ← hv'.1]; rfl
    · change D.bwd.roots v + E.bwd.roots v = (D.fwd.roots v + E.fwd.roots v).map _
      rw [Multiset.map_add, hv.2, hv'.2]

theorem WithRoots.translate (h : D.WithRoots A B) (z : ℂ) :
    (D.translate z).WithRoots A (shifted B z) where
  growth := by
    filter_upwards [h.growth]
    rintro S ⟨⟨_,ha⟩,_,hb⟩
    simp only [Datum.translate, EulerData.omit_translate]
    exact ⟨⟨_,ha.translate _⟩,_,hb.translate _⟩
  tensor := by
    filter_upwards [h.tensor] with v hv
    constructor
    · simp only [Datum.translate, EulerData.roots_translate, hv.1, shifted]
      rw [Multiset.tensor_comm (A v) (B v), ← Multiset.map_mul_tensor, Multiset.tensor_comm]
    · simp only [Datum.translate, EulerData.roots_translate, hv.2, Multiset.map_map]
      congr 1
      funext
      simp only [Function.comp_apply, mul_inv, Complex.cpow_neg, inv_inv]

end Datum

variable {n m : ℕ}

def satakeSeq (π : AutoFamily F n) : RootSeq F :=
  fun v => (π (.finite v)).satake

lemma Datum.WithRoots.of_spherical [Satake.Law]
    {D : Datum F} {π : AutoFamily F n} {τ : AutoFamily F m}
    (hp : π.SphericalAE) (ht : τ.SphericalAE)
    (hr : ∀ᶠ v in cofinite, D.fwd.roots v = (satakeSeq π v).tensor (satakeSeq τ v))
    (hb : D.bwd = D.fwd.bar) :
    D.WithRoots (satakeSeq π) (satakeSeq τ) where
  growth := by
    filter_upwards [eventually_off_finset hp, eventually_off_finset ht,
      eventually_off_finset hr] with S hp ht hr
    have hf : (D.fwd.omit S).HasGrowth ((Satake.rootBound n + Satake.rootBound m : ℕ) : ℝ) := by
      refine ⟨⟨n*m, fun v => ?_⟩, fun v => ?_⟩
      · by_cases hv : v ∈ S
        · simp [EulerData.roots_omit, hv]
        · rw [EulerData.roots_omit_of_notMem _ _ hv, hr v hv, Multiset.card_tensor,
              satakeSeq, satakeSeq, (hp v hv).laws.card, (ht v hv).laws.card]
      · by_cases hv : v ∈ S
        · simp [EulerData.roots_omit, hv]
        rw [EulerData.roots_omit_of_notMem _ _ hv, hr v hv, ← v.resCard_comp]
        intro z hz
        obtain ⟨a,ha,b,hb,rfl⟩ := Multiset.mem_tensor.mp hz
        rw [norm_mul, Real.rpow_natCast, pow_add]
        exact mul_le_mul ((hp v hv).laws.norm_le ha) ((ht v hv).laws.norm_le hb)
          (norm_nonneg _) (by positivity)
    refine ⟨⟨_,hf⟩,_,hf.bar.congr_roots ?_⟩
    funext v
    by_cases hv : v ∈ S <;> simp [hb, EulerData.roots_omit, hv]
  tensor := by
    filter_upwards [hp, ht, hr] with v hp ht hr
    refine ⟨hr, ?_⟩
    rw [hb, EulerData.roots_bar, hr, satakeSeq, satakeSeq,
        Multiset.map_tensor _ _ _ (map_mul conj), Multiset.map_tensor _ _ _ mul_inv,
        hp.laws.unitary, ht.laws.unitary]

end OAI.NumberTheory.Langlands.RS

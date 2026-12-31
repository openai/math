module

public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceCouplet
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Weft

/-!
# Uniform aperture bounds from covering
-/
@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain

lemma Weft.belt {f} {D : Set (Terrain l y)} (d : Weft f D) :
    ∃ D' : Set (Terrain l y), Belt f D' ∧ ∀ Z δ R, swatch D Z f δ R ⊆ swatch D' Z f δ R := by
  obtain ⟨E,b,h⟩ := d
  refine ⟨_, b, fun Z δ R => closure_mono ?_⟩
  rintro _ ⟨t, ht, x, hx, rfl⟩
  obtain ⟨s,hs,l,r⟩ := h t ht
  exact ⟨s,hs,x,hx,by unfold wash sched; rw [l,r]⟩
end Terrain

namespace Legend

variable (f : Face) (D : Set (Terrain l y))

def CarriesAll {Z σ} (L : Legend l y Z σ) (m : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ δ R ε : ℝ, 0 < δ → 0 < ε → L.Carries f D δ R ε (m δ R ε)

namespace Patch

variable {f D} {P : Patch l}

theorem Covers.tour (h : P.Covers f D) (d : Terrain.Weft f D) :
    ∃ m : ℝ → ℝ → ℝ → ℝ, (∀ δ R ε, 1 ≤ m δ R ε) ∧
      ∀ t ∈ D, ∀ Z, Z ⊆ f.slots → Z.Nonempty →
        ∃ (σ : Type) (L : Legend l y Z σ), P.OpenAt L t.venue ∧ L.CarriesAll f D m := by
  let K := {Z : Finset ℕ // Z ⊆ f.slots ∧ Z.Nonempty}
  have kf : Finite K := by
    apply Finite.of_injective
      (fun z : K => (⟨z.1, Finset.mem_powerset.mpr z.2.1⟩ : f.slots.powerset))
    exact fun _ _ e => Subtype.ext (congr_arg (fun t : f.slots.powerset => t.val) e)
  choose ι fin σ L e using fun z : K => h _ z.2.1 z.2.2
  have existsM (δ R ε : ℝ) : ∃ m : ℝ, 1 ≤ m ∧ ∀ z i, (L z i).Honest → (L z i).Calm →
      0 < δ → 0 < ε → (L z i).Carries f D δ R ε m := by
    apply Eventually.exists (f := atTop)
    apply (eventually_ge_atTop _).and
    rw [eventually_all]
    intro z
    rw [eventually_all]
    intro i
    simp only [eventually_imp_distrib_left]
    intro h c hp he
    obtain ⟨_,b,s⟩ := d.belt
    filter_upwards [h.carries c (R := R) b hp he] with m hm
    exact fun u hu v hv => hm u (s _ _ _ hu) v (s _ _ _ hv)
  choose m mp hm using existsM
  refine ⟨m, mp, ?_⟩
  intro t td Z hz ne
  let z : K := ⟨Z, hz, ne⟩
  obtain ⟨i, act, calm⟩ := e z t td
  exact ⟨_, _, act, fun δ R ε => hm δ R ε z i act.honest calm⟩

end Patch
end Legend
end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coin.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Translate

/-!
# Marked classes

We use compact cycles on marked chains with coefficients
in a representation. Relations include simultaneous translation.
This corresponds to locally finite families (mark:family in Paper 4).
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} [Finite E]
    [BM (Space k)]
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)
variable {r s t u v w : List (Step n E)}
variable {T : Space k}

/-- Module of marked classes. -/
abbrev MarkCH (w : List (Step n E)) : Type (max 1 u) :=
  Coin (fun j => marked.translate j w) ρ

namespace MarkCH

/-- Homological grading. -/
abbrev grade (w : List (Step n E)) (i : ℤ) : Submodule ℂ (MarkCH ρ w) :=
  Coin.grade _ _ i

/-- Generator. -/
abbrev of (h : BProper T.toPt) (f : T ⟶ marked p k σ w) :
    CH T →ₗ[ℚ] W →ₗ[ℂ] MarkCH ρ w :=
  Coin.of _ _ h f

lemma ext {M : Type*} [AddCommGroup M] [Module ℂ M] {g g' : MarkCH ρ w →ₗ[ℂ] M}
    (h : ∀ T ht (f : T ⟶ _) x w, g (of ρ ht f x w) = g' (of ρ ht f x w)) :
    g = g' := Coin.ext _ _ h

lemma translate (h) (f : T ⟶ marked p k σ w) (g) (x : CH T) (m : W) :
    of ρ h (f ≫ marked.translate g w) x (ρ g m) = of ρ h f x m :=
  Coin.act _ _ _ _ _ _ _

lemma push {S : Space k} {b : S ⟶ T} (hb : BProper b) (f : T ⟶ marked p k σ w)
    (h₁ h₂) (x : CH S) :
    of ρ h₂ f (push b x) = of ρ h₁ (b ≫ f) x :=
  Coin.push _ _ hb f h₁ h₂ x

def map (g : marked p k σ u ⟶ marked p k σ v)
    (e : ∀ j, marked.translate j u ≫ g = g ≫ marked.translate j v) :
    MarkCH ρ u →ₗ[ℂ] MarkCH ρ v :=
  Coin.Family.lift {
    app h f := (of ρ h (f ≫ g)).toAddMonoidHom
    push := by
      intros
      simp only [LinearMap.toAddMonoidHom_coe, Category.assoc]
      exact push _ ‹_› _ _ _ _
    act := by
      intros
      simp only [LinearMap.toAddMonoidHom_coe, Category.assoc,
                 e]
      rw [← Category.assoc]
      exact translate ..
  }

lemma map_of (g : marked p k σ u ⟶ marked p k σ v)
    (e h) (f : T ⟶ marked p k σ u) (x : CH T) (m : W) :
    map ρ g e (of ρ h f x m) = of ρ h (f ≫ g) x m := by
  unfold map
  rw [Coin.Family.lift_of]
  rfl

lemma map_grade (g : marked p k σ u ⟶ marked p k σ v) (e) (i : ℤ) :
    grade ρ u i ≤ (grade ρ v i).comap (map ρ g e) := by
  apply (Coin.grade_le ..).mpr
  intro T h f x m hx
  rw [Submodule.mem_comap, map_of]
  exact Coin.mem_grade _ _ _ _ hx _

lemma map_id (e) : map ρ (𝟙 (marked p k σ w)) e = LinearMap.id := by
  apply ext; intros
  rw [map_of, Category.comp_id]; rfl

lemma map_comp {a : marked p k σ u ⟶ marked p k σ v} {b : marked p k σ v ⟶ marked p k σ w}
    {c : marked p k σ u ⟶ marked p k σ w} (e : a ≫ b = c) (ha hb hc) :
    map ρ b hb ∘ₗ map ρ a ha = map ρ c hc := by
  apply ext; intros
  rw [LinearMap.comp_apply, map_of, map_of, map_of, Category.assoc, e]

/-- Transport along word equality. -/
def transfer (e : u = v) : MarkCH ρ u →ₗ[ℂ] MarkCH ρ v :=
  e ▸ LinearMap.id

lemma transfer_eq_map (e : u = v) (h) :
    transfer ρ e = map ρ (eqToHom (congrArg (marked p k σ) e)) h := by
  subst e
  exact (map_id ρ h).symm

@[simp] lemma transfer_of (e : u = v) (h) (f : T ⟶ marked p k σ u) (x : CH T) (m : W) :
    transfer ρ e (of ρ h f x m) = of ρ h (f ≫ eqToHom (congrArg (marked p k σ) e)) x m := by
  subst e; simp [transfer]

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications

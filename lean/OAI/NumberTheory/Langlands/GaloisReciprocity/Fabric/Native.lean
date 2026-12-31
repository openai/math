module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Profile.ZoomBasic
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Profiles pulled from Lie quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  (q : LieQuotient K)

open TimeGroup LieQuotient

abbrev inflate (f : Profile q.G) := f.pull q.proj

def Native (f : Profile K) : Prop := f ∈ Set.range (inflate q)

theorem native (f : Profile q.G) : Native q (inflate q f) := ⟨f,rfl⟩

@[simp] theorem mass_inflate (f : Profile q.G) : (inflate q f).mass = f.mass :=
  f.mass_pull q.proj q.proj_surjective

@[simp] theorem moment_inflate (f : Profile q.G) : (inflate q f).moment = f.moment :=
  f.moment_pull q.proj q.proj_surjective

theorem inflate_zero : inflate q 0 = 0 := rfl
theorem inflate_sup (f g) : inflate q (f ⊔ g) = inflate q f ⊔ inflate q g := rfl
theorem inflate_inf (f g) : inflate q (f ⊓ g) = inflate q f ⊓ inflate q g := rfl
theorem inflate_sub (f g) : inflate q (f - g) = inflate q f - inflate q g := rfl
theorem inflate_add (f g) : inflate q (f + g) = inflate q f + inflate q g := rfl

theorem inflate_dual (f) : inflate q f.dual = (inflate q f).dual := by
  ext z
  simp only [inflate, Profile.pull_apply, Profile.dual_apply, map_inv]
  rfl

theorem inflate_right (f : Profile q.G) (z : TimeGroup K) :
    inflate q (f.right (map q.proj z)) = (inflate q f).right z := by
  ext t
  simp [inflate, Profile.pull_apply]

theorem inflate_le {f g} : inflate q f ≤ inflate q g ↔ f ≤ g := by
  refine ⟨?_,fun h _ => h _⟩
  rintro h ⟨z,x⟩
  obtain ⟨y,rfl⟩ := q.proj_surjective x
  exact h (z,y)

theorem isometry_inflate : Isometry (inflate q) := by
  apply Isometry.of_dist_eq
  intro f g
  simp_rw [Profile.dist_eq_mass_sub_add, ← inflate_sub, mass_inflate]

variable {q} {r : LieQuotient K}

theorem inflate_projOfLE (h : q ≤ r) (f : Profile q.G) :
    inflate r (f.pull (projOfLE h)) = inflate q f := by
  ext z
  change f (z.1, projOfLE h (r.proj z.2)) = f (z.1, q.proj z.2)
  rw [projOfLE_proj]

namespace Native

variable {f g : Profile K}

theorem mono (hf : Native q f) (h : q ≤ r) : Native r f := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨_, inflate_projOfLE h a⟩

theorem zero (q : LieQuotient K) : Native q 0 := ⟨0,rfl⟩

theorem sup : Native q f → Native q g → Native q (f ⊔ g) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a ⊔ b,rfl⟩

theorem inf : Native q f → Native q g → Native q (f ⊓ g) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a ⊓ b,rfl⟩

theorem sub : Native q f → Native q g → Native q (f - g) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a - b,rfl⟩

theorem add : Native q f → Native q g → Native q (f + g) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a + b,rfl⟩

theorem dual : Native q f → Native q f.dual := by
  rintro ⟨a,rfl⟩
  exact ⟨a.dual,inflate_dual q a⟩

theorem right (hf : Native q f) (z : TimeGroup K) : Native q (f.right z) := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨_,inflate_right q a z⟩

end Native

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

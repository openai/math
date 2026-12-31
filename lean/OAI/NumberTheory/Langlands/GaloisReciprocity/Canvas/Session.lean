module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Mirror

/-!
# Session

What to set up for a given score and large enough tempo. Here district
agrees with the mask through the mirror. We prepare frames on ribbons
over it; if the score's domain is full this includes both ribbons.

Consumers: Tiles supply (one ribbon), chamber readiness (both).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Angular Tiles
variable {S : Song K} {A : Sky}

variable {J : Static}

def Mirror.Masked (M : Mirror K A) (S : Song K) (D : District A) : Prop :=
  ∀ x : K, M.proj x ∈ D.H ↔ x ∈ S.H

structure Session (q : LieQuotient K) (C : Score S)
    (h : Nat.Primes → K) (pnt : ℝ) (m : ℕ) (T : ℝ)
    (F : Surface A J) (L : Climate J) (M : Mirror K A) : Prop where
  meter : Meter C m T
  damped : C.Damped q (precision T)
  reflects : M.Reflects S h
  sound : F.Sound
  sampling : F.Sampling
  climate : L.Valid
  fire :
    ∃ D : District A, M.Masked S D ∧ Band.PrimeLaw pnt D ∧
      ∀ r : Ribbon A, r.D = D →
        ∀ g ∈ C.D, M.proj g = r.g →
          ∃ P : Sheet K r, P.Sharp M C q T ∧ (P.frame M C m T).Good F L

variable {M : Mirror K A} {D : District A}

namespace Mirror.Masked

variable (hm : M.Masked S D)
include hm

lemma carrier {r : Ribbon A} (hr : r.D = D)
    {g} (hg : M.proj g = r.g) (x) :
    M.proj x ∈ r.carrier ↔ g⁻¹ * x ∈ S.H := by
  rw [r.mem, hr, ← hg, ← map_inv, ← map_mul, hm]

lemma complement : ∃ g, (Ribbon.home D).carrier =
    (Ribbon.shift D (M.proj g)).carrierᶜ := by
  have hn : S.H ≠ ⊤ := by
    intro he
    have := S.index
    rw [he, Subgroup.index_top] at this; omega
  obtain ⟨g, hg⟩ : ∃ g, g ∉ S.H := by
    by_contra! h
    exact hn (top_unique (fun x _ => h x))
  use g
  ext x
  obtain ⟨x, rfl⟩ := M.surj x
  change M.proj x ∈ D.H ↔ _
  rw [hm, Set.mem_compl_iff, hm.carrier rfl (g := g) rfl,
    Subgroup.mul_mem_iff_of_index_two S.index, S.H.inv_mem_iff]
  tauto

end Mirror.Masked

namespace Session

variable {q : LieQuotient K} {C : Score S}
  {h : Nat.Primes → K} {pnt : ℝ} {m : ℕ} {T : ℝ}
  {F : Surface A J} {L : Climate J} (hs : Session q C h pnt m T F L M)
include hs

lemma home :
    ∃ D : District A, M.Masked S D ∧ Band.PrimeLaw pnt D ∧
      ∃ P : Sheet K (.home D), P.Sharp M C q T ∧ (P.frame M C m T).Good F L := by
  obtain ⟨D, hm, hp, h⟩ := hs.fire
  exact ⟨D, hm, hp, h _ rfl 1 C.D.one_mem (map_one _)⟩

lemma both (hc : C.pos = .low) (hd : C.D = ⊤) :
    ∃ f : Bool → Frame (C.tempo m T) A,
      (f false).ribbon.carrier = (f true).ribbon.carrierᶜ ∧
      (∀ i, (f i).Aims (M.ray C .low) (M.ray C .high)) ∧
      (∀ i, (f i).Good F L) := by
  obtain ⟨D, hm, -, h⟩ := hs.fire
  obtain ⟨g, hg⟩ := hm.complement
  obtain ⟨P, hP, hf⟩ := h (.home D) rfl 1 C.D.one_mem (map_one _)
  obtain ⟨P', hP', hf'⟩ := h (.shift D (M.proj g)) rfl g (by rw [hd]; trivial) rfl
  refine ⟨fun i => if i then P'.frame M C m T else P.frame M C m T, hg, ?_, ?_⟩
  · rintro (_|_)
    · exact hP.aims hs.meter hs.damped hc
    · exact hP'.aims hs.meter hs.damped hc
  · rintro (_|_)
    · exact hf
    · exact hf'

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

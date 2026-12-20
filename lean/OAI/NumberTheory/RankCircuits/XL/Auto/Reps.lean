module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Level

/-!
# Transversal and summation API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Non-redundant representatives for a set modulo right multiplication by V.
We do not require saturation of the set. -/
structure Reps {G : Type*} [Group G] (S : Set G) (V : Subgroup G)
    {ι : Type*} (g : ι → G) : Prop where
  mem (i : ι) : g i ∈ S
  cover (x : G) (hx : x ∈ S) : ∃ i, (g i)⁻¹ * x ∈ V
  unique (i j : ι) : (g i)⁻¹ * g j ∈ V → i = j

namespace Reps

variable {G : Type*} [Group G] {S : Set G} {V U : Subgroup G}
  {ι κ : Type*} {g : ι → G} {h : κ → G}


lemma exists_equiv (r : Reps S V g) (s : Reps S V h) :
    ∃ e : ι ≃ κ, ∀ i, (g i)⁻¹ * h (e i) ∈ V := by
  choose e he using fun i => s.cover _ (r.mem i)
  choose f hf using fun j => r.cover _ (s.mem j)
  simp_rw [← QuotientGroup.eq] at he hf
  refine ⟨⟨e, f, fun i => ?_, fun j => ?_⟩, fun i => QuotientGroup.eq.mp (he i).symm⟩
  · exact r.unique _ _ (QuotientGroup.eq.mp ((hf _).trans (he _)))
  · exact s.unique _ _ (QuotientGroup.eq.mp ((he _).trans (hf _)))

lemma sum_equiv [Fintype ι] [Fintype κ] (r : Reps S V g) (s : Reps S V h)
    {Y : Type*} [AddCommMonoid Y] {u : ι → Y} {v : κ → Y}
    (e : ∀ i j, (g i)⁻¹ * h j ∈ V → u i = v j) :
    ∑ i, u i = ∑ j, v j := by
  obtain ⟨f,hf⟩ := r.exists_equiv s
  exact Fintype.sum_equiv f _ _ (fun i => e _ _ (hf i))

lemma left (r : Reps U V g) {a : G} (ha : a ∈ U) :
    Reps U V (fun i => a * g i) where
  mem i := U.mul_mem ha (r.mem i)
  cover x hx := by
    simpa [mul_assoc] using r.cover _ (U.mul_mem (U.inv_mem ha) hx)
  unique i j := by simpa [mul_assoc] using r.unique i j

lemma map {H : Type*} [Group H] (r : Reps U V g)
    (f : G →* H) (hf : Function.Injective f) :
    Reps (U.map f) (V.map f) (fun i => f (g i)) where
  mem i := ⟨_,r.mem i,rfl⟩
  cover := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := r.cover x hx
    exact ⟨i,_,hi,by simp⟩
  unique i j := by
    rintro ⟨x,hx,e⟩
    apply r.unique
    rw [← map_inv, ← map_mul] at e
    rwa [← hf e]

section
variable {X : Type*} [AddCommMonoid X] [DistribMulAction G X] [Fintype ι]

lemma trace_eq [Fintype κ] (r : Reps S V g) (s : Reps S V h)
    {x : X} (hx : ∀ a ∈ V, a • x = x) :
    ∑ i, g i • x = ∑ j, h j • x :=
  r.sum_equiv s (by
    intro i j e
    have := hx _ e
    rwa [mul_smul, inv_smul_eq_iff, eq_comm] at this)

lemma fixed_trace (r : Reps U V g) {x : X} (hx : ∀ a ∈ V, a • x = x)
    {a : G} (ha : a ∈ U) :
    a • (∑ i, g i • x) = ∑ i, g i • x := by
  simpa [Finset.smul_sum, mul_smul] using (r.left ha).trace_eq r hx

end

end Reps

universe u

lemma exists_reps {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} {V : Subgroup G} (c : IsCompact S) (o : IsOpen (V : Set G)) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → G), Reps S V g := by
  let T := (QuotientGroup.mk : G → G ⧸ V) '' S
  have := QuotientGroup.discreteTopology o
  have h : T.Finite := (c.image QuotientGroup.continuous_mk).finite_of_discrete
  choose g hg e using fun i : T => show ∃ x ∈ S, QuotientGroup.mk x = i.val from i.property
  refine ⟨T, h.fintype, g, hg, fun x hx => ?_, fun i j he => Subtype.ext ?_⟩
  · exact ⟨⟨_,x,hx,rfl⟩, QuotientGroup.eq.mp (e _)⟩
  · rw [← e, ← e]
    exact QuotientGroup.eq.mpr he

lemma Level.Good.reps {L M : Level} (h : L.Good) (k : M.Good) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → KA), Reps L.ka M.ka g :=
  exists_reps h.compact_ka k.isOpen_ka

lemma Reps.ig_map {L M : Level} {ι : Type*} {g : ι → KA}
    (h : Reps L.ka M.ka g) : Reps L.ga M.ga (fun i => ig (g i)) :=
  h.map _ ig_injective

end OAI.NumberTheory.RankCircuits.XL.Auto

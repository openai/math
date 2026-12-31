module

public import OAI.NumberTheory.Langlands.SmRep.Multiplicity
public import OAI.NumberTheory.Langlands.SmRep.OuterAdmissible

/-!
# Factorization of irreducible admissible representations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

section

variable {π : SmRep G}

lemma Sub.irred_sub (S : π.Sub) (hne : S ≠ ⊥)
    (h : ∀ T, T ≤ S → T ≠ ⊥ → S ≤ T) : (π.sub S).Irred := by
  refine (irred_iff _).mpr ⟨S.nontrivial_sub_iff.mpr hne,fun T => ?_⟩
  refine or_iff_not_imp_left.mpr fun ht => ?_
  have le : T.map S.incl ≤ S := map_le_iff.mpr fun x _ => S.incl_mem x
  have nt : T.map S.incl ≠ ⊥ := fun he =>
    ht (map_injective S.ses.injective (he.trans (map_bot S.incl).symm))
  apply map_injective S.ses.injective
  dsimp only
  rw [map_top, S.range_incl]
  exact le_antisymm le (h _ le nt)

/-- A finite dimensional subspace detecting subobjects yields a simple subobject. -/
lemma exists_irred_sub_of_detects (U : π.Sub) (hu : U ≠ ⊥)
    (D : Submodule ℂ π) [FiniteDimensional ℂ D]
    (hd : ∀ S : π.Sub, S ≤ U → S ≠ ⊥ → ∃ x ∈ S, x ∈ D ∧ x ≠ 0) :
    ∃ S : π.Sub, S ≤ U ∧ (π.sub S).Irred := by
  let d (S : π.Sub) := S.toSubmodule ⊓ D
  have dfin S : FiniteDimensional ℂ (d S) :=
    Module.Finite.of_injective (Submodule.inclusion (show d S ≤ D from inf_le_right))
      (Submodule.inclusion_injective _)
  let A := {S | S ≤ U ∧ S ≠ ⊥}
  have hn : A.Nonempty := ⟨U, le_rfl, hu⟩
  have w := (measure fun S => Module.finrank ℂ (d S)).wf
  let S := w.min A hn
  obtain ⟨hs,hs'⟩ := w.min_mem A hn
  let T := π.span (d S)
  have ht : T ≤ S := span_le.mpr fun _ hx => hx.1
  obtain ⟨x,hx,xd,xn⟩ := hd S hs hs'
  refine ⟨T, ht.trans hs,
    T.irred_sub (T.ne_bot_iff.mpr ⟨x,π.subset_span ⟨hx,xd⟩,xn⟩) ?_⟩
  intro R hr hr'
  have he : d R = d S :=
    Submodule.eq_of_le_of_finrank_le
      (fun _ h => ⟨ht (hr h.1),h.2⟩)
      (le_of_not_gt (w.not_lt_min A (x := R) ⟨hr.trans (ht.trans hs),hr'⟩))
  change π.span (d S) ≤ R
  rw [← he]
  exact span_le.mpr fun _ h => h.1

end

variable (τ : SmRep (G × H)) {K : Subgroup G} {L : Subgroup H}

def rightFixed (L : Subgroup H) : (τ.pull (.inl G H)).Sub where
  toSubmodule := (τ.pull (.inr G H)).fixed L
  stable := by
    intro g x hx h hh
    rw [show (τ.pull _).ρ h _ = (τ.pull (.inl G H)).ρ g ((τ.pull (.inr G H)).ρ h x)
      from (τ.rightOnLeft h).comm g x, hx h hh]

lemma mem_fixed_prod (x : τ) :
    x ∈ τ.fixed (K.prod L) ↔ x ∈ (τ.pull (.inl G H)).fixed K ∧ x ∈ τ.rightFixed L := by
  constructor
  · intro hx
    exact ⟨fun g hg => hx (g,1) ⟨hg,L.one_mem⟩,fun h hh => hx (1,h) ⟨K.one_mem,hh⟩⟩
  · rintro ⟨hl,hr⟩ ⟨g,h⟩ ⟨hg,hh⟩
    rw [show (g,h) = (g,1)*(1,h) by simp, ρ_mul, show τ.ρ (1,h) x = x from hr h hh]
    exact hl g hg

section

variable {τ} [IsTopologicalGroup G]

/-- If K-fixed vectors are nonzero then every nonzero G-subrepresentation
has K-fixed vectors, since H-translates span. -/
lemma Irred.fixed_in_every_sub (hi : τ.Irred) (hK : IsCompact (K : Set G))
    {x : τ} (hx : x ∈ (τ.pull (.inl G H)).fixed K) (xn : x ≠ 0)
    (S : (τ.pull (.inl G H)).Sub) (hs : S ≠ ⊥) :
    ∃ y ∈ S, y ∈ (τ.pull (.inl G H)).fixed K ∧ y ≠ 0 := by
  let π := τ.pull (.inl G H)
  obtain ⟨z,hz,zn⟩ := S.ne_bot_iff.mp hs
  by_contra! hn
  apply xn
  rw [← π.avg_fixed hK hx]
  refine span_induction (π := τ) (s := {z}) (P := fun t => π.avg K t = 0) (map_zero _)
    (by intros; rw [map_add]; simp only [*, add_zero])
    (by intros; rw [map_smul]; simp only [*, smul_zero]) ?_ (by rw [hi.span zn]; trivial)
  rintro _ rfl ⟨g,h⟩
  rw [show (g,h) = (1,h)*(g,1) by simp, ρ_mul]
  change π.avg K (τ.rightOnLeft h (π.ρ g _)) = 0
  rw [← (τ.rightOnLeft h).map_avg hK,
    hn _ (S.avg_mem hK (S.stable g hz)) (π.avg_mem hK _), map_zero]

omit [IsTopologicalGroup G] in
lemma admissible_sub_rightFixed (ha : τ.Admissible) (hL : IsOpen (L : Set H))
    (S : (τ.pull (.inl G H)).Sub) (hs : S ≤ τ.rightFixed L) :
    ((τ.pull (.inl G H)).sub S).Admissible := by
  intro K hK
  have := ha (K.prod L) (hK.prod hL)
  let f : ((τ.pull (.inl G H)).sub S).fixed K →ₗ[ℂ] τ.fixed (K.prod L) :=
    S.incl.toLinearMap.restrict (fun x hx =>
      (τ.mem_fixed_prod _).mpr ⟨S.incl.mem_fixed hx, hs (S.incl_mem x)⟩)
  exact Module.Finite.of_injective f
    (fun _ _ e => Subtype.ext (S.ses.injective (congrArg (fun x : τ.fixed (K.prod L) => x.val) e)))

end

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
variable {τ}

lemma Irred.factor (hi : τ.Irred) (ha : τ.Admissible) :
    ∃ (π : SmRep G) (σ : SmRep H), π.Irred ∧ σ.Irred ∧ τ.IsIso (π.outer σ) := by
  have := hi.nontrivial
  obtain ⟨x,xn⟩ := exists_ne (0 : τ)
  obtain ⟨K,L,hK,hL,hx⟩ := τ.exists_isCO_prod_fixed x
  obtain ⟨xk,xl⟩ := (τ.mem_fixed_prod x).mp hx
  have := ha (K.prod L) (hK.isOpen.prod hL.isOpen)
  obtain ⟨S,hS,hp⟩ := exists_irred_sub_of_detects (τ.rightFixed L)
    ((Sub.ne_bot_iff _).mpr ⟨x,xl,xn⟩) (τ.fixed (K.prod L)) (by
      intro T ht ht'
      obtain ⟨y,hy,yk,yn⟩ := hi.fixed_in_every_sub hK.isCompact xk xn T ht'
      exact ⟨y,hy,(τ.mem_fixed_prod _).mpr ⟨yk,ht hy⟩,yn⟩)
  have he := hp.scalarEnd_of_admissible (admissible_sub_rightFixed ha hL.isOpen S hS)
  obtain ⟨σ,hs,e⟩ := hi.factors_of_contains hp he
    (Hom.ne_zero_of_injective S.ses.injective hp.nontrivial)
  exact ⟨_,σ,hp,hs,e⟩

end OAI.NumberTheory.Langlands.SmRep

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.TimeLift
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AbTime
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# The universal rational torsor has a unique lift of time

Application of fun:straight.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AbTime

open FundamentalCurve.Sites Function TopologicalSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MetrizableSpace G]
  {H : Type} [Group H]

/-- No continuity assumption on the extra (time) factor. -/
private theorem noTwist (a : AbTime K) (f : K →ₜ* G) (hf : Surjective f)
    (r : HasRoots H) (ψ : G × Disc H →ₜ* G)
    (e : ψ.comp (.inl _ _) = .id G) : ψ = .fst _ _ := by
  have e1 (g : G) : ψ (g, 1) = g := DFunLike.congr_fun e g
  have : CompactSpace G := Surjective.compactSpace (map_continuous f) hf
  apply DFunLike.ext
  rintro ⟨g, t⟩
  change ψ (g, t) = g
  rw [show (g, t) = ((g, 1) : G × Disc H) * (1, t) by simp, map_mul, e1]
  suffices ψ (1, t) = 1 by rw [this, mul_one]
  by_contra h
  obtain ⟨q, hq⟩ := LieQuotient.separates h
  have : Finite (Subgroup.center q.G) :=
    a.finite_center (q.proj.comp f) (q.proj_surjective.comp hf)
  let n := Nat.card (Subgroup.center q.G)
  obtain ⟨y, hy⟩ := r (Disc.of.symm t) n Nat.card_pos
  let x := ψ (1, Disc.of y)
  have c : q.proj x ∈ Subgroup.center q.G := by
    refine Subgroup.mem_center_iff.mpr fun u => ?_
    obtain ⟨v, rfl⟩ := q.proj_surjective u
    rw [← map_mul, ← map_mul]
    exact congrArg q.proj (by unfold x; rw [← e1 v, ← map_mul, ← map_mul]; congr 1; simp)
  have cx : q.proj x ^ n = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, c⟩ : Subgroup.center q.G)))
  have ey : x ^ n = ψ (1, t) := by simp [x, ← map_pow, hy]
  exact hq (by rw [← ey, map_pow, cx, map_one])

variable {k : Type} [CommRing k] {D : Display k} {L : TransLaw D G}

/-- There is exactly one lift of time on this universal torsor:
on the given transport itself, extension to the time quotient. -/
theorem uniqueLift (a : AbTime K) (f : K →ₜ* G) (hf : Surjective f)
    (u : Universal L) (r : HasRoots H) (t : TimeLift H L) :
    ∃! W : TransLaw t.deck.quot G, W.pull t.deck.incl = L := by
  have e : L = L.push (.id G) := TransLaw.ext fun _ _ => rfl
  refine ⟨t.flow.push (.fst _ _), ?_, ?_⟩
  · exact (t.push_pull _).trans e.symm
  · intro W h
    obtain ⟨ψ, hψ, rfl⟩ := (t.classify u (.id G) W).mp (h.trans e)
    rw [noTwist a f hf r ψ hψ]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AbTime

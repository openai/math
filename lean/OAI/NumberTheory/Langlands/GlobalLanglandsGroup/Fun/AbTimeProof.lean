module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AbTime
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Center
import OAI.NumberTheory.Langlands.QuotientSeparation

/-! Abelianization and time splitting (P6 fun:straight). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

private lemma unique
    (h : ∀ q : LieQuotient K, Finite (Subgroup.center q.G))
    (s : Multiplicative ℝ →* TimeGroup K)
    (ht : ∀ t, (s t).1 = t) (hc : ∀ t, s t ∈ Subgroup.center (TimeGroup K))
    (t : Multiplicative ℝ) :
    s t = (t, 1) := by
  refine Prod.ext (ht t) ?_
  by_contra ne
  obtain ⟨q,hq⟩ := LieQuotient.separates ne
  have := h q
  have mem (x : Multiplicative ℝ) : q.proj (s x).2 ∈ Subgroup.center q.G := by
    rw [Subgroup.mem_center_iff]
    rintro g
    obtain ⟨k,rfl⟩ := q.proj_surjective g
    rw [← map_mul, ← map_mul]
    exact congrArg (fun p : TimeGroup K ↦ q.proj p.2)
      (Subgroup.mem_center_iff.mp (hc x) (1,k))
  let n := Nat.card (Subgroup.center q.G)
  let x := Multiplicative.ofAdd (t.toAdd / n)
  have hx : x ^ n = t := by
    change n • (t.toAdd / n) = t.toAdd
    have hn : 0 < n := Nat.card_pos
    rw [nsmul_eq_mul]
    field_simp
  apply hq
  change q.proj (s t).2 = q.proj 1
  rw [← hx, map_pow, Prod.pow_snd, map_pow, map_one]
  let a : Subgroup.center q.G := ⟨_, mem x⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x := a))

theorem abTime [HasPicard K] [PicardLaws K] [PicardAb K] :
    AbTime K := by
  have h (q : LieQuotient K) := finite_center_quotient K q.proj q.proj_surjective
  refine ⟨inferInstance, inferInstance, ?_, ?_, unique K h⟩
  · intro G _ _ _ _ f hf
    have : CompactSpace G := hf.compactSpace f.continuous
    have := IsLie.isCompactLie G
    exact finite_center_quotient K f hf
  · refine ⟨ContinuousMonoidHom.inl _ _, (fun t ↦ ⟨rfl,?_⟩), fun s hs ↦ ?_⟩
    · rw [Subgroup.mem_center_iff]
      intro p
      exact Prod.ext (mul_comm ..) ((mul_one _).trans (one_mul _).symm)
    · exact DFunLike.ext _ _ (unique K h s.toMonoidHom (fun t ↦ (hs t).1) (fun t ↦ (hs t).2))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

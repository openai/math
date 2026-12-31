module

public import OAI.NumberTheory.Langlands.Matches
public import OAI.NumberTheory.Langlands.PlaceTowerComp

/-!
# Matching at the path of an evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace PlaceTower.Path

variable {T : PlaceTower} {p : Nat.Primes}

/-- The embedding obtained by following the path. -/
def choice (q : T.Path p) (F : GField) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (q.emb.toRingHom.comp F.emb)

theorem choice_eq (q : T.Path p) {F : GField} {n} (h : F ≤ T.K n) :
    q.choice F = T.through h (q.place n) := by
  refine RingHom.ext fun x => congrArg (algebraMap (QpBar p) (Cp p)) ?_
  change q.emb (F.emb x) = q.level n (GField.incl h x)
  rw [← q.emb_emb, GField.emb_incl]

end PlaceTower.Path

namespace Base

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  {T : PlaceTower} {p : Nat.Primes} {e : (B.prime p).Eval}
  {F : GField} {ι : F →+* Cp p}

theorem matches_iff :
    B.Matches T e ι ↔ ι = (B.path p e T).choice F := by
  constructor
  · rintro ⟨n, h, v, hv, rfl⟩
    have he : (B.path p e T).place n = v := Subtype.ext (B.sector_eq_iff.mpr hv)
    rw [PlaceTower.Path.choice_eq _ h, he]
  · rintro rfl
    obtain ⟨n, h⟩ := T.cofinal F
    exact ⟨n, h, (B.path p e T).place n, B.picks_sector .., PlaceTower.Path.choice_eq _ h⟩

theorem matches_choice (B : Base) [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    (T : PlaceTower) (p) (e : (B.prime p).Eval) (F) :
    B.Matches T e ((B.path p e T).choice F) :=
  matches_iff.mpr rfl

theorem Matches.eq_through (hm : B.Matches T e ι) {n} (h : F ≤ T.K n)
    {v : AbovePrime (T.K n) p} (hv : e.Picks (B.place (T.K n) (.finite v))) :
    ι = T.through h v := by
  rw [matches_iff.mp hm, PlaceTower.Path.choice_eq _ h]
  exact congrArg (T.through h) (Subtype.ext (B.sector_eq_iff.mpr hv))

theorem Matches.witness (hm : B.Matches T e ι) {n} (h : F ≤ T.K n) :
    ∃ v : AbovePrime (T.K n) p,
      e.Picks (B.place (T.K n) (.finite v)) ∧ ι = T.through h v :=
  ⟨(B.path p e T).place n, B.picks_sector .., hm.eq_through h (B.picks_sector ..)⟩

theorem Matches.restrict (hm : B.Matches T e ι) {E : GField} (h : E ≤ F) :
    B.Matches T e (ι.comp (GField.incl h)) := by
  rw [matches_iff.mp hm, matches_iff]
  refine RingHom.ext fun x =>
    congrArg (algebraMap (QpBar p) (Cp p))
      (congrArg (B.path p e T).emb (GField.emb_incl _ _))

end Base

end OAI.NumberTheory.Langlands

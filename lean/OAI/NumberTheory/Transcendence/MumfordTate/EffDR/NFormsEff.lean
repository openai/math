module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.WordsEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.FormsSemi
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegAPI
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData

/-! # Effective global forms -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

namespace NForms

local macro "FRAME " R:ident ppSpace X:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R]
        ($X:ident : SchFT $R) [AGFrame $X], $t)

@[effect] lemma can_mk :
    Can (FRAME R X, ALL i, INPUT l : DWords Γ(X.X, ⊤),
      ALL hl : l.Deg i, getE (mk X l hl)) := by
  eff_intro R _ _ X _ i l hl
  eff_use l
  · eff
  · exact ⟨hl, (mk_eq_iff _ _ _ _).mp rfl⟩

lemma unpack :
    Can (FRAME R X, ALL (i : ℤ) (x : (cx X).E i), getE x ⟶ₑ
      SOME l : DWords Γ(X.X, ⊤), SOME hl : l.Deg i, ensureE (mk X l hl = x) (getE l)) := by
  eff_intro R _ _ X _ i x h
  eff_obtain l hl := h
  eff_use l
  eff_use hl.1
  eff_split
  · eff
  · exact (mk_eq_iff ..).mpr hl.2

variable [RegAPI] [FullMapAPI] [SubAPI]

lemma can_smul :
    Can (ERING R, ESCH R X, INPUT i, smulOps R ((cx X).E i)) := by
  eff_intro R _ _ _ _ X _ _ i a x
  eff_obtain l hl e := unpack R X i x
  · eff
  rw [← e, smul_mk]
  eff

lemma can_ops :
    Can (ERING R, ESCH R X, cxOps (cx X)) := by
  eff_intro R _ _ _ _ X _ _
  eff_split
  · eff_intro i
    eff_split
    · eff_split
      · rw [← mk_nil]
        eff
      · eff_intro x y
        eff_obtain l hl e := unpack R X i x
        · eff
        eff_obtain m hm f := unpack R X i y
        · eff
        rw [← e, ← f, ← mk_append]
        eff
    · eff_intro x
      rw [← neg_one_smul R x]
      eff [can_smul]
  · eff_intro i j e x
    subst j
    eff_obtain l hl e := unpack R X i x
    · eff
    rw [← e, ← mk_diff]
    eff

omit [SubAPI] in
lemma can_map :
    Can (ERING R, ESCH R X Y, INPUT g : Y ⟶ X, getE ((NΓ R).map g.op)) := by
  eff_intro R _ _ _ _ X _ _ Y _ _ g i x
  eff_obtain l hl e := unpack R X i x
  · eff
  rw [← e, map_mk]
  eff

lemma can_aff (semiForms : FormsSemi) :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X], INPUT i,
      enumerate ((cx X).E i) ∧ₑ semiEqE ((cx X).E i)) := by
  eff_intro R _ _ _ _ X _ _ _ i
  eff_split
  · eff_apply can_enum_surj
      {l : DWords Γ(X.X, ⊤) // l.Deg i} _ (fun l ↦ mk X l.val l.property)
    · intro x
      obtain ⟨l,hl,e⟩ := mk_surj X x
      exact ⟨⟨l,hl⟩,e⟩
    all_goals eff
  · eff_intro x y
    rw [← sub_eq_zero, sub_eq_add_neg]
    eff_obtain l hl e := unpack R X i (x + -y)
    · eff [can_ops]
    rw [← e, mk_eq_zero_iff]
    eff_apply semiForms _ _ (Sp.adj X.π) l <;> eff

end NForms
end OAI.NumberTheory.Transcendence.Effective

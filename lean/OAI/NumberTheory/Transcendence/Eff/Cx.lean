module

public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.Eff.VectorMap

/-! # Effective cochain complexes

Modules, maps, enumeration, semidecision of equality.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.CxEff

/-- Represented cochain complexes. -/
scoped macro "RCX " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X b =>
    `(ALL ($X:ident : Cx) [∀ i, ERep (Cx.E $X i)], $b)

/-- Effective cochain complexes. -/
scoped macro "ECX " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X b =>
    `(RCX $X, cxOps $X ⟶ₑ $b)

@[effect] lemma f :
    Can (RCX X Y, INPUT g : X ⟶ₖ Y, getE g.f) := by
  eff_intro' X Y (g,h)
  eff_apply h

@[effect] lemma mk :
    Can (RCX X Y, INPUT g, ALL h, getE (⟨g,h⟩ : X ⟶ₖ Y)) := by
  eff_intro' X Y (g,hg) h
  eff_apply hg

@[effect] lemma id :
    Can (RCX X, getE (Cx.Hom.id X)) := by
  eff_intro' X i
  rw [Cx.Hom.id_f]
  eff

@[effect] lemma comp :
    Can (RCX X Y Z, INPUT (g : Y ⟶ₖ Z) (h : X ⟶ₖ Y), getE (g.comp h)) := by
  eff_intro' X Y Z g h i
  rw [Cx.Hom.comp_f]
  eff

@[effect] lemma cat_id :
    Can (RCX X, getE (𝟙 X)) := by
  eff_intro' X
  eff_apply id X

@[effect] lemma cat_comp :
    Can (RCX X Y Z, INPUT (g : X ⟶ Y) (h : Y ⟶ Z), getE (g ≫ h)) := by
  eff_intro' X Y Z g h
  rw [Cx.comp_eq]
  eff

@[effect] lemma hom_addOps :
    Can (RCX X Y, (INPUT i, addGroupOps (Y.E i)) ⟶ₑ addGroupOps (X ⟶ₖ Y)) := by
  eff_intro' X Y +_
  eff_split
  · eff_split
    · eff_intro i
      rw [Cx.Hom.zero_f]
      eff
    · eff_intro g h i
      rw [Cx.Hom.add_f]
      eff
  · eff_intro g i
    rw [Cx.Hom.neg_f]
    eff

example : Can (RCX X, ECX Y, addGroupOps (X ⟶ Y)) := by eff

@[effect] lemma cl :
    Can (ALL (X : Cx) (i : ℤ) [ERep (X.E i)],
      INPUT x : X.E i, ALL _ : X.Cycle x, getE (X.cl x)) := by
  eff_intro' X i x hx
  eff_use x
  · eff
  · exact ⟨hx,rfl⟩

@[effect] lemma cyclesCl :
    Can (ALL (X : Cx) (i : ℤ) [ERep (X.E i)], getE (X.cyclesCl i)) := by
  eff_intro' X i x
  rw [Cx.cyclesCl_apply]
  have : X.Cycle x.val := x.property
  eff

@[effect] lemma H :
    Can (RCX X Y, INPUT (g : X ⟶ₖ Y) (i : ℤ), getE (g.H i)) := by
  eff_intro' X Y g i (a,ha)
  eff_obtain x hx := ha
  eff_use g.f i x
  · eff
  · exact ⟨hx.1.map g, by rw [← hx.2, Cx.Hom.H_cl _ hx.1]⟩

@[effect] lemma H_addOps :
    Can (ALL (X : Cx) (i : ℤ) [ERep (X.E i)],
      addGroupOps (X.E i) ⟶ₑ addGroupOps (X.H i)) := by
  eff_intro' X i +_
  eff_split
  · eff_split
    · eff_use 0
      · eff
      · simp
    · eff_intro (a,ha) (b,hb)
      eff_obtain x hx := ha
      eff_obtain y hy := hb
      eff_use x + y
      · eff
      · exact ⟨hx.1.add hy.1, by rw [Cx.cl_add hx.1 hy.1, hx.2, hy.2]⟩
  · eff_intro (a,ha)
    eff_obtain x hx := ha
    eff_use -x
    · eff
    · exact ⟨hx.1.neg, by rw [Cx.cl_neg hx.1, hx.2]⟩

@[effect] lemma H_smulOps :
    Can (ALL (R : Type*) [Ring R] [ERep R]
             (X : Cx) (i : ℤ) [X.Scalar R] [ERep (X.E i)],
      smulOps R (X.E i) ⟶ₑ smulOps R (X.H i)) := by
  eff_intro' R X i r (a,ha)
  eff_obtain x hx := ha
  eff_use r • x
  · eff
  · exact ⟨hx.1.smul r, by rw [Cx.cl_smul _ hx.1, hx.2]⟩

@[effect] lemma semilinear :
    Can (RCX X Y,
      ALL (R : Type*) (S : Type*) [Ring R] [Ring S]
          [X.Scalar R] [Y.Scalar S] (σ : R →+* S),
      INPUT (g : X ⟶ₖ Y) (i : ℤ), ALL h : g.Semilinear σ,
      getE (g.fSemilinear h i) ∧ₑ getE (g.HSemilinear h i)) := by
  eff_intro' X Y R S σ g i h
  eff_change getE (g.f i) ∧ₑ getE (g.H i)
  eff

@[effect] lemma linear :
    Can (RCX X Y, ALL (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R],
      INPUT (g : X ⟶ₖ Y) (i : ℤ), ALL h : g.Linear R,
      getE (g.fLinear h i) ∧ₑ getE (g.HLinear h i)) := by
  eff_intro' X Y R g i h
  eff_change getE (g.f i) ∧ₑ getE (g.H i)
  eff

/-! ## Enumeration and semidecision -/

@[effect] lemma semi_cycle :
    Can (ECX X, INPUT i, semiEqE (X.E (i+1)) ⟶ₑ
      INPUT x : X.E i, semi (X.Cycle x)) := by
  unfold Cx.Cycle
  eff

@[effect] lemma dec_cycle :
    Can (ECX X, INPUT i, decEqE (X.E (i+1)) ⟶ₑ
      INPUT x : X.E i, getE (X.Cycle x)) := by
  unfold Cx.Cycle
  eff

@[effect] lemma semi_bdry :
    Can (ECX X, INPUT i, enumerate (X.E (i-1)) ⟶ₑ semiEqE (X.E i) ⟶ₑ
      INPUT x : X.E i, semi (X.Bdry x)) := by
  eff_intro' X i x
  rw [Cx.bdry_iff (sub_add_cancel i 1)]
  eff

@[effect low] lemma enum_H :
    Can (ALL (X : Cx) (i : ℤ) [ERep (X.E i)],
      enumerate (X.E i) ⟶ₑ (INPUT x : X.E i, semi (X.Cycle x)) ⟶ₑ
      enumerate (X.H i)) := by
  eff_intro' X i +_ +_
  eff_apply can_enum_surj {x : X.E i // X.Cycle x} _ (fun x ↦ X.cl x.val)
  · intro a
    obtain ⟨x,hx,e⟩ := X.cl_surj a
    exact ⟨⟨x,hx⟩,e⟩
  · eff
  · eff_intro x
    have := x.property
    eff

@[effect low] lemma semiEq_H :
    Can (ALL (X : Cx) (i : ℤ) [ERep (X.E i)],
      addGroupOps (X.E i) ⟶ₑ
      (INPUT x : X.E i, ALL _ : X.Cycle x, semi (X.Bdry x)) ⟶ₑ
      semiEqE (X.H i)) := by
  eff_intro' X i (a,ha) (b,hb)
  eff_obtain x hx := ha
  eff_obtain y hy := hb
  rw [← hx.2, ← hy.2, Cx.cl_eq_cl hx.1 hy.1]
  have := hx.1.sub hy.1
  eff

lemma decEq_H :
    Can (ALL (X : Cx) (i : ℤ) [ERep (X.E i)],
      addGroupOps (X.E i) ⟶ₑ
      (INPUT x : X.E i, ALL _ : X.Cycle x, getE (X.Bdry x)) ⟶ₑ
      decEqE (X.H i)) := by
  eff_intro' X i (a,ha) (b,hb)
  eff_obtain x hx := ha
  eff_obtain y hy := hb
  rw [← hx.2, ← hy.2, Cx.cl_eq_cl hx.1 hy.1]
  have := hx.1.sub hy.1
  eff

example :
    Can (ECX X,
      (INPUT j, enumerate (X.E j) ∧ₑ semiEqE (X.E j)) ⟶ₑ
      INPUT i, addGroupOps (X.H i) ∧ₑ enumerate (X.H i) ∧ₑ semiEqE (X.H i)) := by
  eff

/-! ## Shifts -/

@[effect] lemma sign : Eff Cx.sign := by
  eff_intro i
  unfold Cx.sign
  eff_cases h : Even i
  · rw [Int.even_iff]
    eff
  · rw [Int.negOnePow_even _ h, Units.val_one]
    eff
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h), Units.val_neg, Units.val_one]
    eff

@[effect] lemma reindex :
    Can (RCX X, ALL (i j : ℤ) (h : i=j), getE (X.reindex h) ∧ₑ getE (X.reindexH h)) := by
  eff_intro' X i j h
  subst j
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma shift_val :
    Can (RCX X, ALL i n : ℤ, getE (@Cx.shift.val X i n)) := by
  eff_intro' X i n (x,h)
  eff_apply h

@[effect] lemma shift_mk :
    Can (RCX X, ALL (i n j : ℤ) (h : i+n=j), getE (Cx.shift.mk (X := X) h)) := by
  eff_intro' X i n j h
  subst j
  eff_intro (x,h)
  eff_apply h

@[effect] lemma shift_ops :
    Can (ECX X, INPUT n, cxOps (X.shift n)) := by
  eff_intro' X n
  eff_split
  · eff_intro i
    eff_change addGroupOps (X.E (i+n))
    eff
  · eff_intro i j h x
    rw [← Cx.shift.mk_val ((X.shift n).d h x), Cx.shift.val_d]
    eff

@[effect] lemma shift_smul :
    Can (RCX X, ALL (R : Type*) [Ring R] [X.Scalar R] [ERep R] (i n : ℤ),
      smulOps R (X.E (i+n)) ⟶ₑ smulOps R ((X.shift n).E i)) := by
  eff_intro' X R i n +h
  eff_apply h

@[effect] lemma shift_enumerate :
    Can (RCX X, ALL i n : ℤ, enumerate (X.E (i+n)) ⟶ₑ enumerate ((X.shift n).E i)) := by
  eff_intro' X i n +h
  eff_apply h

@[effect] lemma shift_semiEqE :
    Can (RCX X, ALL i n : ℤ, semiEqE (X.E (i+n)) ⟶ₑ semiEqE ((X.shift n).E i)) := by
  eff_intro' X i n +h
  eff_apply h

@[effect] lemma shift_decEqE :
    Can (RCX X, ALL i n : ℤ, decEqE (X.E (i+n)) ⟶ₑ decEqE ((X.shift n).E i)) := by
  eff_intro' X i n +h
  eff_apply h

@[effect] lemma shift_map :
    Can (RCX X Y, INPUT (g : X ⟶ₖ Y) (n : ℤ), getE (g.shift n)) := by
  eff_intro' X Y g n i x
  rw [← Cx.shift.mk_val ((g.shift n).f i x), Cx.Hom.val_shift]
  eff

@[effect] lemma shift_H :
    Can (RCX X, ALL (i n j : ℤ) (h : i+n=j), getE (Cx.shift.HEquiv X h)) := by
  eff_intro' X i n j h
  eff_split
  · eff_intro (a,ha)
    eff_obtain x hx := ha
    dsimp only
    rw [← hx.2, Cx.shift.HEquiv_cl _ hx.1]
    have := (Cx.shift.cycle_val x).mpr hx.1
    eff
  · eff_intro (a,ha)
    eff_obtain x hx := ha
    dsimp only
    rw [← hx.2, Cx.shift.HEquiv_symm_cl _ hx.1]
    have := (Cx.shift.cycle_mk h x).mpr hx.1
    eff

end OAI.NumberTheory.Transcendence.Effective.CxEff

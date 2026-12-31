module

public import OAI.NumberTheory.Langlands.ToriRaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Alignment
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.ToriNeutral

/-! # The standard P5 quake shapes always have neutral steps -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p) (f r : Fold g.d.Leg)

lemma slot_step (i : g.d.Leg) : (g.slot l).step i = (g.d.letter i).toStep g.n := by
  change (g.d.turned _ _ i).toStep _ = _
  rw [Lists.turned_of_zero (by simp)]

lemma shape_neutral (s : Bool) :
    Neutral l.perm ((g.shape l f r).profile s).word := by
  have ha : ((g.slot l).arr false).Blocks g.d.hi g.d.copies :=
    g.d.goodHist_hi.blocks panel
  apply Arrangement.neutral_turned (ha.neutral l.perm) f.turn (b := (g.shape l f r).arr s)
  intro i
  change _ = ((g.slot l).step i).map _
  rw [slot_step]
  rfl

lemma slot_shape (k : g.d.High → ℤ)
    (hk : ∀ i, g.d.turned l.perm (g.d.highFold k).turn i = g.d.letter i) :
    g.slot l = g.shape l (g.d.highFold k) (g.d.highFold k) := by
  apply QuakeShape.ext
  · funext s; cases s <;> rfl
  · funext i
    rw [slot_step,← hk i]
    rfl

lemma shape_legal (z) :
    (⟨g.shape l f f,z⟩ : l.Quake).Legal :=
  ⟨g.shape_neutral l f f,Or.inl rfl⟩

lemma slot_legal (z) :
    (⟨g.slot l,z⟩ : l.Quake).Legal := g.shape_legal ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

variable (p : Nat.Primes)

private noncomputable def root (j : ℤ) : unitBall (Tilt p.val (Cp p.val)) :=
  (AG.pfrobEquiv _ p.val ^ j) (Tilt.pFlat p.val)

private lemma root_step (j : ℤ) : ‖root p (j+1)‖ = ‖root p j‖ ^ p.val := by
  rw [← norm_pow,root,root,add_comm,zpow_add,zpow_one]
  rfl

private lemma root_lt (j : ℤ) : ‖root p j‖ < 1 := by
  induction j using Int.induction_on with
  | zero =>
    rw [root,zpow_zero]
    change ‖Tilt.pFlat p.val‖ < 1
    rw [Tilt.norm_pFlat]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  | succ j ih =>
    rw [root_step]
    exact pow_lt_one₀ (norm_nonneg _) ih p.property.ne_zero
  | pred j ih =>
    by_contra! he
    have hb := one_le_pow₀ he (n:=p.val)
    rw [← root_step,sub_add_cancel] at hb
    exact ih.not_ge hb

private lemma root_pos (j : ℤ) : 0 < ‖root p j‖ := by
  rw [norm_pos_iff,root,map_ne_zero_iff _ (RingEquiv.injective _), ← norm_pos_iff,
    Tilt.norm_pFlat]
  have := p.property.pos
  positivity

private lemma root_anti : StrictAnti fun j => ‖root p j‖ := by
  apply strictAnti_int_of_succ_lt
  intro j
  rw [root_step]
  exact pow_lt_self_of_lt_one₀ (root_pos p j) (root_lt p j) p.property.one_lt

private lemma hue_root (j : ℤ) :
    hue p (some j) = Tag.standard p _ (root_lt p j) :=
  Tag.F_standard ..

lemma hue_standard (k) : ∃ q hq, hue p k = Tag.standard p q hq := by
  cases k with
  | some j => exact ⟨_,_, hue_root p j⟩
  | none =>
    refine ⟨0,by simp, Tag.ext ?_⟩
    simp [hue,pTag,Tag.standard_α]

open _root_.WittVector in
lemma hue_distinct {k k' : Option ℤ} (h : k ≠ k') :
    ¬ Associated (hue p k).α (hue p k').α := by
  have z : ‖constantCoeff (hue p none).α‖ = 0 := by
    rw [hue,pTag,Tag.residual_α,map_natCast,CharP.cast_eq_zero,norm_zero]
  have s j : ‖constantCoeff (hue p (some j)).α‖ = ‖root p j‖ := by
    rw [hue_root,Tag.standard_α,map_sub,map_natCast,CharP.cast_eq_zero,zero_sub,
      norm_neg,constantCoeff_apply,teichmuller_coeff_zero]
  intro he
  obtain ⟨u,e⟩ := he.map (show _ →+* _ from constantCoeff)
  have a := congrArg norm e
  have un : ‖u.val‖ = 1 := unitBall.isUnit_iff.mp u.isUnit
  rw [norm_mul,un,mul_one] at a
  apply h
  cases k <;> cases k'
  · rfl
  · rw [z,s] at a
    exact ((root_pos p _).ne a).elim
  · rw [s,z] at a
    exact ((root_pos p _).ne' a).elim
  · rw [s,s] at a
    exact congrArg some ((root_anti p).injective a)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p)

lemma tones_standard (a k) : (⟨a, g.tones p k⟩ : l.Quake).Standard := by
  rintro (i|j)
  · exact Coil.hue_standard p _
  · exact Fin.elim0 j

lemma lids_standard (a) : (⟨a, g.lids p⟩ : l.Quake).Standard :=
  g.tones_standard l a _

lemma tags_standard (a k) : (⟨a, g.tags p k⟩ : l.Quake).Standard :=
  g.tones_standard l a _

lemma hue_distinct_of {i j} (x y : StringTag p) (hx : x = Coil.hue p i)
    (hy : y = Coil.hue p j) (h : i ≠ j) :
    ¬ Associated x.α y.α := by rw [hx,hy]; exact Coil.hue_distinct p h

lemma legal_wall (f r : Fold g.d.Leg) (h : f.Wall r) :
    (⟨g.shape l f r, g.tags p f.turn⟩ : l.Quake).Legal := by
  obtain ⟨_,w,i,j,s,he,he',hne⟩ := h
  exact ⟨g.shape_neutral l f r,Or.inr ⟨i,j,⟨w,s,he,he'⟩,
    hue_distinct_of _ _ (i:=some (f.turn i)) (j:=some (f.turn j)) rfl rfl (fun e => hne (Option.some.inj e))⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

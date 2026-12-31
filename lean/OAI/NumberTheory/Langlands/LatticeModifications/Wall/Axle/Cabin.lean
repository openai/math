module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Via
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Lifting cabin moves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}

open _root_.OAI.NumberTheory.Langlands.Witt Scene

variable {F : FieldOver R.toGround} {C : Scene S F} {s : ℝ} {L : ℕ}

lemma red_local {G : Ground} (F : FieldOver G) : IsLocalHom (red F) := by
  constructor
  intro x h
  rw [red,WittVector.isUnit_iff_coeff_zero,WittVector.map_coeff] at h
  rw [WittVector.isUnit_iff_coeff_zero,unitBall.isUnit_iff]
  exact le_antisymm (x.coeff 0).property (not_lt.mp (mt F.residue_eq_zero.mpr h.ne_zero))

lemma red_marks (C : Scene S F) (i) :
    red F (marks C i) = R.unjet R.home (S.tags ⊤ (0 : S.inputs R.home) i) := by
  obtain ⟨i,j⟩ := i
  rw [S.rationalClutch.unjet]
  have h := (C.residueMap i).tag j
  rw [C.residueMap_base] at h
  exact h

def Borrow (a : S.Changes F.W) (g : S.Actor ⊤ F.ring) : Prop :=
  Ink.draw a = Ink.draw (Changes.map (R.unjet F.ring) g)

lemma borrow (C : Scene S F) {g : S.Actor ⊤ F.ring}
    (h : (Actor.map F.red g).Fits 0) :
    ∃ a, Changes.Fit (marks C) a ∧ Borrow a g ∧
      Changes.map (red F) a = Changes.map (R.unjet R.home) (Actor.map F.red g) := by
  refine Ink.lift_draw (red_local F) (red_marks C)
    (Changes.Fit.map h _ (fun _ ↦ rfl)) _ ?_
  rw [← Ink.draw_map,← Changes.map_comp]
  have sq : (red F).comp (R.unjet F.ring) =
      (R.unjet R.home).comp (R.jetMap ⊤ F.red) :=
    RingHom.ext (R.map_unjet F.red)
  rw [sq]; rfl

variable {a : S.Changes F.W} {g : S.Actor ⊤ F.ring}

lemma Borrow.cut_draw (h : Borrow a g) (s : ℝ) (L : ℕ) :
    Ink.draw (Changes.map (cut F s L) a) =
      Ink.draw (Changes.map ((cut F s L).comp (R.unjet F.ring)) g) := by
  rw [Changes.map_comp,Ink.draw_map,h,← Ink.draw_map]

lemma Borrow.compat (h : Borrow a g) (ha : Changes.Fit (marks C) a)
    {q : S.inputs F.ring} (hg : g.Fits q) (sound : Sound C s L q) :
    Changes.map (cut F s L) a =
      Changes.map ((cut F s L).comp (R.unjet F.ring)) g := by
  refine Ink.draw_inj (ha.map _ ?_) (Changes.Fit.map hg _ (fun _ ↦ rfl)) (h.cut_draw s L)
  intro i
  rw [RingHom.comp_apply,Shape.tags,Ground.tag,R.unjet_of,map_sub,map_natCast,
    WittVector.map_teichmuller]
  exact Ideal.Quotient.eq.mpr (sound i)

lemma Borrow.one (h : Borrow a g) (ha : Changes.Fit (marks C) a)
    (hg : Actor.lower (m := ↑L) le_top g = 1) (s : ℝ) :
    Changes.map (cut F s L) a = 1 := by
  obtain ⟨f,e⟩ := cut_factors (le_refl L) (R.unjet F.ring) s
  refine Ink.draw_inj (ha.map _ (fun _ ↦ rfl)) (Changes.fit_one _) ?_
  rw [h.cut_draw,← e,Changes.map_comp]
  change Ink.draw (Changes.map f (Actor.lower le_top g)) = _
  rw [hg,map_one]

lemma elevate {m : ℕ} [NeZero m] {A : R.Alg} {q : S.inputs A} {c : S.Actor m A}
    (hc : c.Fits q) : ∃ g : S.Actor ⊤ A, g.Fits q ∧ Actor.lower le_top g = c := by
  have pos : (0:ℕ∞) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let f : R.Jet ⊤ A →+* R.Jet m A := JetRing.lower le_top
  have loc : IsLocalHom f := by
    constructor
    intro x hx
    obtain ⟨y,rfl⟩ := JetRing.of_surjective x
    rw [show f _ = _ from JetRing.lower_of le_top y,JetRing.isUnit_of_iff pos] at hx
    exact hx.map _
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := JetRing.of_surjective x
    exact ⟨_,JetRing.lower_of le_top y⟩
  exact Ink.lift loc surj (fun _ ↦ R.lower_tag le_top _) hc

theorem cabin (S : Shape R) : CabinLaw S where
  exactMatch {F C} y s {L m} high := exactMatch y s high
  simulate {F C s L m _ q c y x} sews zero sound hc := by
    obtain ⟨g,hg,rfl⟩ := elevate hc
    have hr : (Actor.map F.red g).Fits 0 := by
      rw [← zero]; exact hg.map _
    obtain ⟨a,ha,b,e⟩ := borrow C hr
    exact ⟨tow ha y,tow_sews ha y hg sound (b.compat ha hg sound) sews,
      tow_strings ha y, _,hr,tow_badge ha y hr e,Actor.lower_map ..⟩
  restore {F C} y {c} hc := by
    let g := Actor.map (fromBase F.ring) c
    have r : Actor.map F.red g = c := by
      unfold g
      rw [← Actor.map_comp]
      have : fromBase F.ring ≫ F.red = 𝟙 _ := by simp
      rw [this,Actor.map_id]
    obtain ⟨a,ha,b,e⟩ := borrow C (g := g) (by rwa [r])
    rw [r] at e
    exact ⟨tow ha y,tow_badge ha y hc e,tow_strings ha y,
      fun L low s ↦ tow_agrees ha y (b.one ha
        (by unfold g; rw [Actor.lower_map,low,map_one]) s)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

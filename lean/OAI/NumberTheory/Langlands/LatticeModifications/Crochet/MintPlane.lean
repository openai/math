module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Equalizer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pictorial
public import OAI.NumberTheory.Langlands.LatticeModifications.Castel
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

/-!
# Twin raw mint

CT: mint at the paired pane. Striking markings and their extras.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Wall AG FieldSetup _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

def buckleEquiv (a : S.QuakeShape) : (a.profile false).Panel ≃ a.Buckle where
  toFun j := ⟨(a.profile false).payor j, (a.profile false).postIndex j⟩
  invFun
    | ⟨none,i⟩ => .inl i
    | ⟨some i,_⟩ => .inr i
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by
    rintro ⟨_|i, k⟩
    · rfl
    · exact congrArg (Sigma.mk (some i)) (Subsingleton.elim (α := Fin 1) ..)

lemma buckleEquiv_panel (j) :
    a.buckles (buckleEquiv a j) = (a.arr false).panelEquiv j := by cases j <;> rfl

lemma seat_struck (j) :
    (a.profile false).seat (.inl ((buckleEquiv a j).2,true)) =
      (a.profile false).struck j := by cases j <;> rfl

variable {h : Neutral l.perm (a.profile false).word}
  {O : Layer (a.one false h)} {T : Trait (a.one false h)}
  {X : Model O T} {h₁ : (1 : ℕ∞) ≤ O.level}
  (P : X.Pictorial h₁) {D b : ℕ}


/-- Coupled physical offer on the paired panel.
`m` extrudes a direction close through physical inspection depth d.
Both frame receipts are available through tag agreement. -/
structure PlayedPair (D : ℕ) {C : Scene (a.one false h) l.field}
    (y : C.Framed) (sig : (Marks.twin a).Song b) (f : (Marks.twin a).Atom → ℝ) (d : ℝ)
    (j : (a.profile false).Panel) (v : ((a.profile false).step j).UpperIdx → l.field.ring) : Prop where
  pred : ∀ t ∈ Set.Icc 0 d, ReadyTags C t →
    S.Receipt D t ((y ()).bank ((a.profile false).pred j))
      (sig (Marks.away (buckleEquiv a j) false)) (f (Marks.away (buckleEquiv a j) false))
  shot : ∃ (v' : _ → l.field.ring) (m : ((a.profile false).shot j).Bank (AinfQ p (Cp p))),
    (∀ i, ‖v' i - v i‖ ≤ Real.exp (-d)) ∧ (a.profile false).Extrudes j v' m ∧
    ∀ t ∈ Set.Icc 0 d, ReadyTags C t →
      S.Receipt D t
        ((y ()).bank ((a.profile false).struck j) * ((a.profile false).shot j).includeFrame m)
        (sig (Marks.away (buckleEquiv a j) true)) (f (Marks.away (buckleEquiv a j) true))

set_option backward.isDefEq.respectTransparency.types false in
structure Paired (D ℓ : ℕ) (level : (ℓ : ℕ∞) ≤ O.level)
    (u : Album X.farm (Marks.twin a) b) : Prop where
  valid : u.Valid
  tuneful : ∀ sig ∈ u.songs, Tuneful (M := Marks.twin a) sig
  usual (k w) :
    u.horiz ((Marks.twin a).usual (Marks.first a) k w) =
      X.farm.hrz ((a.one false h).deskMask () ((a.profile false).seat w))
  pred (j) :
    u.horiz (Marks.away (buckleEquiv a j) false) =
      X.farm.hrz ((a.one false h).deskMask () ((a.profile false).pred j))
  pair (j) :
    ∑ lane, (u.horiz (Marks.away (buckleEquiv a j) lane) -
      u.horiz (Marks.home (buckleEquiv a j))) =
      EPicR.pull X.farm.gdSp (EPicR.cls (P.Line ⟨(),j⟩))
  sings {r} (hr : 0 < r) (x : X.space l.field.ring) {C : Scene (a.one false h) l.field}
    (y : C.Framed)
    (hy : (X.map ≫ O.base ≫ (a.one false h).forget level).app x =
      ((a.one false h).forget le_top).app y.pilot.data)
    (e : ∀ j, (P.Line ⟨(),j⟩).val.Frame x) (hx hz) :
    u.asks ⟨l.field.valEnv hr,x,hx,hz⟩ (fun sig f d =>
      Played (Marks.twin a) D (Marks.first a) y sig (r • f) (r*d) ∧
      ∀ j, PlayedPair D y sig (r • f) (r*d) j (P.v x _ (e j)))

class MintPlane (l : S.Scope p) : Prop where
  twin {a : S.QuakeShape} {h : Neutral l.perm (a.profile false).word}
      {O : Layer (a.one false h)} {T : Trait (a.one false h)} {X : Model O T}
      [PerfectLocal p.val X.special.space] [PerfectLocal p.val X.special.gd.arr]
      (walk : Walkup X.farm)
      {h₁ : (1 : ℕ∞) ≤ O.level} (P : X.Pictorial h₁)
      {D b ℓ} (deal : Deal l D b ℓ) (level : (ℓ : ℕ∞) ≤ O.level) :
    ∃ u, Paired (b := b) P D ℓ level u

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {level : (ℓ : ℕ∞) ≤ O.level}
  {u : Album X.farm (Marks.twin a) b} {P}

set_option backward.isDefEq.respectTransparency.types false in
lemma Paired.calibrate (hu : Paired (X := X) (h₁ := h₁) P D ℓ level u)
    (G : Tiara a ι) (hg : G.Good p) (f : ι → ℝ) (g : a.Buckle → ℝ) :
    Pie.tally u.horiz (G.hope p (G.base.full f) g) =
      ∑ i, f i • X.farm.hrz (webWidth h (G.color i)) +
      ∑ j, g (buckleEquiv a j) • EPicR.pull X.farm.gdSp (EPicR.cls (P.Line ⟨(),j⟩)) := by
  rw [Tiara.hope, Marks.tally_transfer]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact calibrate_one G.base hg.toGood h X.farm.hrz (fun m => u.horiz (Marks.embed a m)) hu.usual f
  rw [← (buckleEquiv a).sum_comp]
  simp only [hu.pair]

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet

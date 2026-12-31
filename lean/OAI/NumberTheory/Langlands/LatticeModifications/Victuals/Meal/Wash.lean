module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Salver
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till.Etch

/-!
# Eventual polishing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}

lemma clear (h : Y.Season d) : Y.farm.Clear where
  chart := h.climate.charted
  airy := h.climate.fresh.toAiry
  dense := h.day.good.dense

variable [LiftAPI R.toGround] [PrincipalizeLaw S]

lemma wash {X : Model O T} (f : Y.Hoist X) (h : Y.Season d)
    {I : QIdeal X.space} (fg : I.FG)
    (sub : I.vanishing ⊆ X.farm.param.sec.zeroSet)
    (keeps : X.gd.KeepsIdeal I) :
    ∀ᶠ i in often Y, ∃ D : EStamp i.X.gd,
      D.stamp.ideal = I.pull (i.down.trans f).map := by
  refine eventually_iff.mpr fun i => ?_
  let g := i.down.trans f
  have Weed' : Weed i.X.farm.job (I.pull g.map) := by
    refine ⟨fg.pull _, ?_⟩
    change i.X.farm.param.sec.zeroSetᶜ ⊆ (I.pull g.farmMap.map).vanishingᶜ
    erw [QIdeal.vanishing_pull, ← param_center g.farmMap]
    exact Set.compl_subset_compl.mpr (Set.preimage_mono sub)
  obtain ⟨Z, a, ha, -, D, prize⟩ :=
    PrincipalizeLaw.ideal h.layer i.clean Weed' (keeps.map g.gd)
  refine ⟨i.extend h a ha, ⟨a, rfl⟩, ?_⟩
  rintro j ⟨b, hb⟩
  refine ⟨D.pull b.gd, ?_⟩
  change (D.stamp.pull b.map).ideal = _
  erw [QIdeal.Stamp.ideal_pull, prize.ideal, ← hb]
  rfl

variable [SeasonAPI S]

def Cut (i : Station Y) (L : (till Y u).Horizon) (v : Walk Y → ℝ) (A : Set (Walk Y)) : Prop :=
  ∃ d : VDivR i.X.farm.param, RealCoeff.Rational d ∧ (till Y u).Fits i v d ∧
    (let M := L i - ((till Y u).farm i).cl d
     ∀ z : Walk i.X, drops i.down z ∈ A → Farm.Mild z M ∧ Farm.Mild z (-M))

omit [LiftAPI R.toGround] [PrincipalizeLaw S] in
lemma etch (h : Y.Season d) {L : (till Y u).Horizon} {v A}
    (hc : ∀ᶠ i in often Y, Cut i L v A) :
    (till Y u).Etch L v A where
  paid := ⟨trivial, hc.mono fun _ ⟨d, r, f, _⟩ => ⟨d, r, f⟩⟩
  mild := hc.mono fun i ⟨_, _, f, m⟩ => by
    erw [Till.fc_def, f.fee_eq (fine h _)]
    exact m

lemma etch_reed {X : Model O T} (f : Y.Hoist X) (h : Y.Season d) (pos : 0 < u)
    {a : X.farm.Accent} {p : X.farm.Reed} {L A}
    (hp : p.Certified a L A) :
    (till Y u).Etch
      (fun (i : Station Y) => EPicR.pull (i.down.trans f).special.gdMap L)
      (fun z => p.eval (drops f z) / u)
      (drops f ⁻¹' A) := by
  apply etch h
  refine (wash f h hp.pure.fg hp.pure.sub hp.pure.keeps).mono fun i ⟨D, eq⟩ => ?_
  obtain ⟨d, r, g, m⟩ := hp.polish (clear (i.season h)) (i.down.trans f).farmMap rfl ⟨D.stamp, eq⟩
  refine ⟨d, r, ?_, m⟩
  intro z
  exact (g z).trans (mul_div_cancel₀ _ pos.ne').symm

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! Transposition after pulling to the arena. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}
  {T I Y W : Space k} {beam : I ⟶ T} {tie : Y ⟶ T} {seat : W ⟶ I}
  {start : T ⟶ latSpace p k n E} {M : (isoJet.gd p k n E (range a t)).Action start}
  {r : MarkRange w a t l} {s : MarkRange u a t l}
  (R : Rail σ r beam tie seat M)


local notation "F" => latSpace.F p k n 1 σ

private def deck : pb start F ⟶ pb (chain.src p k w) F :=
  pb.lift (pb.fst .. ≫ R.leg) (pb.snd ..)
    (by rw [Category.assoc,R.src,pb.condition])

private lemma deck_cart :
    IsPullback (pb.fst ..) R.deck R.leg (pb.fst ..) :=
  .of_bot (by rw [R.src]; exact pb.isPullback ..) rfl (pb.isPullback ..)

private def floor : I ⟶ pb start F :=
  pb.lift beam (R.arm ≫ returnLeg.base ..)
    (by rw [Category.assoc,← returnLeg.src, ← R.cartA.w_assoc,R.src])

private lemma floor_cart :
    IsPullback R.floor R.arm R.deck (returnLeg.drop ..) :=
  .of_right R.cartA (pb.hom_ext R.cartA.w rfl) R.deck_cart

private def panel :=
  R.deck ≫ returnLeg.lattices _ _ (𝟙 _)

private def lock :=
  R.arm ≫ returnLeg.clutch ..

private lemma trunk :
    IsPullback R.lock R.floor (isoJet.ends ..) R.panel :=
  R.floor_cart.flip.paste_horiz (returnLeg.isPullback_drop ..)


variable [ChowBM k] [Biv (Space k)]

abbrev mark (c : Op R.leg) : Op R.stop := c.base R.cartY
abbrev run (c : Op R.leg) : Op R.arm := c.base R.cartA

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]

def emit (c : Op R.leg) : Op start := (chain.orient ..).thenAs c R.src

private lemma rel_run {i : I ⟶ latSpace p k n E} (h : R.arm ≫ returnLeg.base .. = i)
    (hr : BRep R.leg) (c : Op R.leg) :
    (returnLeg.orient ..).thenAs (R.run c) h =
      ((R.emit c).base (pb.isPullback _ F)).thenAs ((isoJet.orient ..).base R.trunk) h := by
  have rep := (chain.orient_strong p k w).rep
  unfold returnLeg.orient emit
  have j := (returnLeg.strong_orientDrop w l F (𝟙 _)).rep
  have e := R.floor_cart
  have f := pb.isPullback (chain.src p k w) F
  erw [Op.thenAs_base _ _ rep hr f R.deck_cart rfl,
       Op.assoc _ _ _ (rep.base f) j (hr.base R.cartA) _ _ e.w.symm h,
       Op.assoc _ _ _ (rep.base f) (hr.base R.deck_cart) (j.base e.flip) rfl h rfl h]


  have q := Op.interchange (c.base R.deck_cart) (returnLeg.orientDrop ..)
    (hr.base R.deck_cart) j e rfl e.w.symm
  unfold returnLeg.orientDrop at q
  rw [Op.base_base,Op.base_base] at q
  exact congrArg (fun x => ((chain.orient p k w).base f).thenAs x h) q

variable {R} {S : Rail σ s beam tie seat M}

private lemma boost {X Y A C D : Space k} {f : Y ⟶ X} (x : Op f)
    {g : C ⟶ A} (y : Op g)
    {i i' : D ⟶ Y} {j j' : C ⟶ X} {h h' : D ⟶ C} {b : D ⟶ A}
    {r : IsPullback i h f j} {s : IsPullback i' h' f j'}
    {e : h ≫ g = b} {d : h' ≫ g = b}
    (a : i = i') (c : j = j') (w : h = h') :
    y.thenAs (x.base r) e = y.thenAs (x.base s) d := by subst_vars; rfl

lemma Linked.run (z : R.Linked S) (hr : BRep R.leg) (hs : BRep S.leg)
    {c : Op R.leg} {d : Op S.leg} (e : R.emit c = S.emit d) :
    (returnLeg.orient ..).thenAs (R.run c) z.base =
      (returnLeg.orient ..).thenAs (S.run d) rfl := by
  rw [R.rel_run z.base hr,S.rel_run rfl hs,e]
  exact boost _ _ z.clutch
    (prod.hom_ext rfl (show pb.fst .. ≫ R.leg ≫ chain.tgt .. = pb.fst .. ≫ S.leg ≫ _ from
      by rw [z.tgt]))
    (pb.hom_ext rfl z.base)

end OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail

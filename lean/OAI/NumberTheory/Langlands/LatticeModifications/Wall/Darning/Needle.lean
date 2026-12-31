module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# A roof with an arc chart

Low interface for pressure reads at an exchange wall. The roof compares
horizontal prices on the *special* fibre. To make use of it we also
provide a chart over the *total* space whose specializations agree.
It only needs to carry the arcs we will actually read (expressed by
`Through`); for example, the chart can carry additional parameters to
accommodate tag flex. `Valid` ensures that any arc deformed into the special
fibre on this chart can still use the roof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

variable {R : Roster} {S : Shape R} {O : Layer S}

structure Darning (X : Farm O) (S' : Shape R) (ℓ : ℕ) where
  cover : Space R.k
  src : cover ⟶ X.special.space
  tgt : cover ⟶ S'.atlas ℓ
  gd : GD.Map (X.special.gd.restrict src) (S'.gd ℓ) tgt
  sheet : Space R.k
  over : sheet ⟶ X.space
  right : sheet ⟶ S'.atlas ℓ

namespace Darning

variable {X : Farm O} {S' : Shape R} {ℓ : ℕ} (n : Darning X S' ℓ)

structure Valid (H : (S'.Panel → ℝ) → EPicR X.special.gd) : Prop where
  level : (1 : ℕ∞) ≤ ℓ
  surj : ZarSurj n.src
  horizon (w) : EPicR.pull (X.special.gd.restrictMap n.src) (H w) =
    EPicR.pull n.gd (EPicR.pull (S'.forgetMap level) (S'.widthPrice w))
  charted : Charted n.sheet
  lift {A : R.Alg} [PerfectRing A R.p] [IsLocalRing A] [IsDomain A]
    (x : X.special.space A) (a : n.sheet A) (h : n.over.app a = X.spIncl.app x) :
    ∃ b, n.src.app b = x ∧ n.tgt.app b = n.right.app a

def Through {A : R.Alg} (x : X.space A) (y : S'.atlas ⊤ A) : Prop :=
  ∃ a, n.over.app a = x ∧ n.right.app a = (S'.forget le_top).app y

variable {Ŝ : Shape R} {P : Layer Ŝ} {Y : Farm P}
  {s : Y.special.space ⟶ X.special.space}
  (F : GD.Map Y.special.gd X.special.gd s)
  (f : Y.space ⟶ X.space)

def cross :
    GD.Map (Y.special.gd.restrict (pb.fst s n.src)) (X.special.gd.restrict n.src)
      (pb.snd s n.src) :=
  ((Y.special.gd.restrictMap _).trans F).lift _ (pb.condition ..).symm

/-- Precompose, via pullback of the cover and sheet. -/
def pull : Darning Y S' ℓ where
  cover := pb s n.src
  src := pb.fst ..
  tgt := pb.snd .. ≫ n.tgt
  gd := (n.cross F).trans n.gd
  sheet := pb f n.over
  over := pb.fst ..
  right := pb.snd .. ≫ n.right

private lemma pbZar {X Y Z : Space R.k} (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : ZarSurj g) : ZarSurj (pb.fst f g) := by
  intro A x p
  obtain ⟨a, ha, hb⟩ := hg (f.app x) p
  refine ⟨a, ha, fun B φ u => ?_⟩
  obtain ⟨y, hy⟩ := hb φ u
  exact ⟨⟨(_, y), (f.naturality ..).trans hy.symm⟩, rfl⟩

variable {n}
variable {H : (S'.Panel → ℝ) → EPicR X.special.gd}

lemma Valid.pull (hn : n.Valid H)
    (w : s ≫ X.spIncl = Y.spIncl ≫ f)
    (ch : Charted n.sheet → Charted (pb f n.over)) :
    (n.pull F f).Valid (fun u => EPicR.pull F (H u)) where
  level := hn.level
  surj := pbZar s hn.surj
  horizon u := by
    change EPicR.pull (Y.special.gd.restrictMap (pb.fst s n.src)) (EPicR.pull F (H u)) =
      EPicR.pull ((n.cross F).trans n.gd) _
    rw [EPicR.pull_comp, ← hn.horizon, ← EPicR.pull_comp, ← EPicR.pull_comp,
      pull_eq_of_arr (a := (Y.special.gd.restrictMap _).trans F)
        (b := (n.cross F).trans (X.special.gd.restrictMap _)) (pb.condition ..) rfl]
  charted := ch hn.charted
  lift {A} _ _ _ x a ha := by
    have wx : X.spIncl.app (s.app x) = f.app (Y.spIncl.app x) :=
      congrArg (fun g : Y.special.space ⟶ X.space => g.app x) w
    obtain ⟨b,hb,hc⟩ := hn.lift (s.app x) a.val.2
      ((a.property.symm.trans (congrArg f.app ha)).trans wx.symm)
    exact ⟨⟨(x,b), hb.symm⟩, rfl,hc⟩

lemma Through.pull {A : R.Alg} (x : Y.space A) {y}
    (h : n.Through (f.app x) y) :
    (n.pull F f).Through x y := by
  obtain ⟨a,hx,hy⟩ := h
  exact ⟨⟨(x,a), hx.symm⟩, rfl,hy⟩

section ModelMap

variable {O' : Layer S} {T U : Trait S} {N : Model O T} {M : Model O' U}
  (n : Darning N.farm S' ℓ) (g : M.Map N)

def pre : Darning M.farm S' ℓ :=
  n.pull (Y := M.farm) g.special.gdMap g.map

variable {n}

lemma Valid.pre {H} (hn : n.Valid H)
    (ch : Charted n.sheet → Charted (pb g.map n.over)) :
    (n.pre g).Valid (fun u => EPicR.pull g.special.gdMap (H u)) :=
  hn.pull _ _ g.comm ch

lemma Through.pre {A : R.Alg} (x : M.space A) {y}
    (h : n.Through (g.map.app x) y) :
    (n.pre g).Through x y := h.pull _ _ _

end ModelMap


lemma pull_forget (S : Shape R) {l m k : ℕ∞} (h : m ≤ l) (i : k ≤ m) (u) :
    EPicR.pull (S.forgetMap h) (EPicR.pull (S.forgetMap i) u) =
      EPicR.pull (S.forgetMap (i.trans h)) u := by
  have hf : S.forget h ≫ S.forget i = S.forget (i.trans h) := by
    ext _ x : 2
    exact S.forget_forget ..
  rw [← EPicR.pull_comp]
  refine DFunLike.congr_fun (pull_eq_of_arr hf ?_) _
  exact (congrArg GD.Map.arr ((S.equivariant_forget h).gd_trans (S.equivariant_forget i))).symm.trans
    (Reframe.Equivariant.gd_congr _ _ hf)

lemma horizon_low (X : Special O) {l : ℕ∞} (h : l ≤ O.level)
    (i : 1 ≤ l) (w : S.Panel → ℝ) :
    X.hrz w = EPicR.pull (X.lowMap h) (EPicR.pull (S.forgetMap i) (S.widthPrice w)) := by
  rw [X.hrz_eq (i.trans h), X.pull_low, X.pull_low, pull_forget]

lemma sheet_sp {T : Trait S} (M : Model O T)
    {l : ℕ∞} (h : l ≤ O.level) {A : R.Alg} (x : M.special.space A) :
    (M.map ≫ O.base ≫ S.forget h).app (M.spIncl.app x) = (M.special.low h).app x :=
  congrArg (fun z => (S.forget h).app (O.base.app z)) x.property

section Plain

variable {T : Trait S} (M : Model O T)
  (h : (ℓ : ℕ∞) ≤ O.level)

/-- Ordinary needle (no second side). -/
def plain : Darning M.farm S ℓ where
  cover := M.special.space
  src := 𝟙 _
  tgt := M.special.low h
  gd := (M.special.gd.restrictMap (𝟙 _)).trans (M.special.lowMap h)
  sheet := M.space
  over := 𝟙 _
  right := M.map ≫ O.base ≫ S.forget h

lemma valid_plain (h₁ : (1 : ℕ∞) ≤ ℓ) (ch : Charted M.space) :
    (plain M h).Valid M.farm.hrz where
  level := h₁
  surj := by
    intro A x p
    exact ⟨1, p.isPrime.one_notMem, fun _ _ _ => ⟨_,rfl⟩⟩
  horizon u := by
    change EPicR.pull (M.special.gd.restrictMap (𝟙 _)) (M.special.hrz u) =
      EPicR.pull ((M.special.gd.restrictMap _).trans (M.special.lowMap h)) _
    rw [EPicR.pull_comp, horizon_low M.special h h₁]
  charted := ch
  lift {A} _ _ _ x a ha := by
    change a = M.spIncl.app x at ha
    subst a
    refine ⟨x,rfl,?_⟩
    exact (sheet_sp M h x).symm

lemma through_plain {A : R.Alg} (x : M.space A) (y : S.atlas ⊤ A)
    (hy : O.base.app (M.map.app x) = (S.forget le_top).app y) :
    (plain M h).Through x y := by
  refine ⟨x,rfl,?_⟩
  exact (congrArg (S.forget h).app hy).trans (S.forget_forget ..)

end Plain

end Darning
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

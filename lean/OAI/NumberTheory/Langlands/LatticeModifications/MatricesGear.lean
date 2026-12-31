module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corr
public import OAI.NumberTheory.Langlands.AG.Cancel

/-! # The space through which whiskering factors -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (A u v B : List (Step n E))

def chain.mid : chain p k (A ++ (u ++ B)) ⟶ chain p k u :=
  right p k A _ ≫ left p k u B

def gear : Space k :=
  pb (pair.fst p k u v) (chain.mid p k A u B)

namespace gear
open chain

def fst : gear p k A u v B ⟶ chain p k (A ++ (u ++ B)) := pb.snd ..

def core : gear p k A u v B ⟶ pair p k u v := pb.fst ..

lemma isPullback : IsPullback (core p k A u v B) (fst ..) (pair.fst ..) (mid ..) :=
  pb.isPullback ..

variable {p k A u v B} in
@[reassoc]
lemma condition : core p k A u v B ≫ pair.fst .. = fst .. ≫ mid .. :=
  (isPullback ..).w

def inR : gear p k A u v B ⟶ pb (pair.fst p k u v) (left p k u B) :=
  pb.lift (core ..) (fst .. ≫ right ..) (by rw [Category.assoc, gear.condition]; rfl)

def inL : gear p k A u v B ⟶
    pb (pair.fst p k (u ++ B) (v ++ B)) (right p k A _) :=
  pb.lift (inR .. ≫ Corr.outRight ..) (fst ..) rfl

def full : gear p k A u v B ⟶ pair p k (A ++ (u ++ B)) (A ++ (v ++ B)) :=
  inL .. ≫ Corr.outLeft ..

def snd : gear p k A u v B ⟶ chain p k (A ++ (v ++ B)) :=
  full .. ≫ pair.snd ..

variable {p k A u v B}

lemma right_square : IsPullback (inR p k A u v B) (fst ..) (pb.snd ..) (right ..) :=
  .of_right (gear.isPullback ..) rfl (pb.isPullback ..)

lemma in_square : IsPullback (inR p k A u v B) (inL ..) (Corr.outRight ..) (pb.fst ..) :=
  .of_bot right_square rfl (pb.isPullback ..)

lemma full_fst : full p k A u v B ≫ pair.fst .. = fst .. := rfl

lemma full_snd : full p k A u v B ≫ pair.snd .. = snd .. := rfl

@[reassoc]
lemma snd_left : snd p k A u v B ≫ left .. = fst .. ≫ left .. := by
  unfold snd full Corr.outLeft
  erw [Category.assoc, Category.assoc, pair.lift_snd_assoc, append_left]
  rfl

@[reassoc]
lemma snd_mid : snd p k A u v B ≫ mid .. = core .. ≫ pair.snd .. := by
  unfold snd full Corr.outLeft mid
  erw [Category.assoc, Category.assoc, pair.lift_snd_assoc, append_right_assoc, Category.assoc,
    ← Category.assoc]
  change (inR p k A u v B ≫ Corr.outRight ..) ≫ pair.snd .. ≫ left .. = _
  erw [Category.assoc, Corr.outRight, pair.lift_snd_assoc, append_left]
  rfl

@[reassoc]
lemma snd_right : snd p k A u v B ≫ right .. ≫ right .. = fst .. ≫ right .. ≫ right .. := by
  unfold snd full Corr.outLeft
  erw [Category.assoc, Category.assoc, pair.lift_snd_assoc, append_right_assoc, Category.assoc,
    ← Category.assoc]
  change (inR p k A u v B ≫ Corr.outRight ..) ≫ pair.snd .. ≫ right .. = _
  erw [Category.assoc, Corr.outRight, pair.lift_snd_assoc, append_right]
  rfl

variable {X : Space k}

lemma ext {f g : X ⟶ gear p k A u v B} (h : f ≫ fst .. = g ≫ fst ..)
    (w : f ≫ snd .. = g ≫ snd ..) : f = g :=
  (gear.isPullback ..).hom_ext (pair.hom_ext
    (by rw [Category.assoc, Category.assoc, gear.condition, ← Category.assoc, h]; rfl)
    (by rw [Category.assoc, Category.assoc, ← snd_mid, ← Category.assoc, w]; rfl)) h

section
variable {f : X ⟶ chain p k (A ++ (u ++ B))} {g : X ⟶ chain p k (A ++ (v ++ B))}
    (l : f ≫ left .. = g ≫ left ..) (r : f ≫ right .. ≫ right .. = g ≫ right .. ≫ right ..)

include l r in
def lift : X ⟶ gear p k A u v B :=
  pb.lift (pair.lift (f ≫ mid ..) (g ≫ mid ..)
    (by simp only [mid, Category.assoc, left_src, ← chain.condition]
        rw [← Category.assoc, l]; rfl)
    (by simp only [mid, Category.assoc, chain.condition]
        simpa only [Category.assoc] using congrArg (· ≫ src ..) r)) f rfl

@[reassoc] lemma lift_fst : lift l r ≫ fst .. = f := rfl

@[reassoc] lemma lift_snd : lift l r ≫ snd .. = g :=
  append_ext (by rw [Category.assoc, snd_left, lift_fst_assoc, l])
    (append_ext (by rw [Category.assoc, Category.assoc, ← mid, snd_mid]; rfl)
      (by rw [Category.assoc, Category.assoc, snd_right, lift_fst_assoc, r]; rfl))
end

end gear

variable {p k} [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)]

private lemma route_twice
    {P X Y Z U V : Space k} {f : P ⟶ X} {g : U ⟶ Y} {h : V ⟶ Z}
    (a : Y ⟶ X) (b : Z ⟶ Y)
    {l : pb f a ⟶ U} (el : l ≫ g = pb.snd ..) {r : pb g b ⟶ V} (er : r ≫ h = pb.snd ..)
    {G : Space k} {t : G ⟶ pb f a} {s : G ⟶ pb g b} {j : G ⟶ Z}
    (ej : s ≫ pb.snd .. = j) (sq : IsPullback t s l (pb.fst ..)) (out : IsPullback t j (pb.snd ..) b)
    (e : (s ≫ r) ≫ h = j) (pf : BProper f) (pg : BProper g) (ph : BProper h) (α : Op f) :
    Op.route b r er (Op.route a l el α) =
      (α.base (out.paste_horiz (pb.isPullback ..))).post _ e := by
  have pl : BProper l := .of_comp (by rw [el]; exact pf.base (pb.isPullback ..)) pg.rep
  have pr : BProper r := .of_comp (by rw [er]; exact pg.base (pb.isPullback ..)) ph.rep
  change (((α.base (pb.isPullback ..)).post l el).base (pb.isPullback ..)).post r er = _
  rw [Op.post_base _ pl pg.rep _ sq ej out, Op.post_post _ (pl.base sq) pr ph.rep _ _ e,
    Op.base_base]

variable {u v}

lemma Corr.in_gear (prop : ∀ u' v' : List (Step n E), BProper (pair.fst p k u' v'))
    (α : Corr p k u v) :
    left A (right B α) = (α.base (gear.isPullback ..)).post _ gear.full_fst :=
  route_twice _ _ (l := outRight ..) rfl (r := outLeft ..) rfl rfl
    gear.in_square gear.right_square rfl (prop ..) (prop ..) (prop ..) α

end OAI.NumberTheory.Langlands.LatticeModifications

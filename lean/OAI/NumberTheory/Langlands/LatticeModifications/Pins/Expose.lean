module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Weft
public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Exposing a cell

Input: one PP-free system has its arrow ranks matched asymptotically via
a family of module functors. (No tensor functor structure on this family.)
After specifying a battery cell, we have a corresponding weft between
the cell systems on the plain wires. Certain specified operators are linked
**on the nose** to their images.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open ActionA Filter
open scoped Topology

variable {A C B : Ac.{0}} [Tensor A] [Tensor C] [Tensor B] {I : Type}
    {U : UFrame I} {P : WireSys C} {Q : WireSys B} {J : TFun A C} {j : TFun A B}

variable (F : I → ModFun (panelAct J) (panelAct j)) (P Q)

def strand {R : C} (p : P.pred R) (s : ∀ i, Q.pred (F i R)) : Prop :=
  ∃ c : Cospan R, c.eval P = p ∧
    ∀ i, (c.eval (Q.toRawPP.pull (F i).toAF) : Q.pred _) = s i


namespace strand

variable {R S : C}

theorem top : strand P Q F (⊤ : P.pred R) (fun _ => ⊤) :=
  ⟨.top R, Cospan.eval_top P.toPP R, fun i => Cospan.eval_top (PP.pull Q.toPP (F i).toAF) R⟩

theorem bot : strand P Q F (⊥ : P.pred R) (fun _ => ⊥) :=
  ⟨.bot R, Cospan.eval_bot P.toPP R, fun i => Cospan.eval_bot (PP.pull Q.toPP (F i).toAF) R⟩

variable {P Q F} {p q : P.pred R} {s t : ∀ i, Q.pred (F i R)}

theorem inf (a : strand P Q F p s) (b : strand P Q F q t) :
    strand P Q F (p ⊓ q) (fun i => s i ⊓ t i) := by
  obtain ⟨c,rfl,h⟩ := a
  obtain ⟨d,rfl,k⟩ := b
  refine ⟨c.inf d, c.eval_inf P.toPP d, fun i => ?_⟩
  dsimp only
  rw [← h, ← k]
  exact c.eval_inf (PP.pull Q.toPP (F i).toAF) d

theorem sup (a : strand P Q F p s) (b : strand P Q F q t) :
    strand P Q F (p ⊔ q) (fun i => s i ⊔ t i) := by
  obtain ⟨c,rfl,h⟩ := a
  obtain ⟨d,rfl,k⟩ := b
  refine ⟨c.sup d, c.eval_sup P.toPP d, fun i => ?_⟩
  dsimp only
  rw [← h, ← k]
  exact c.eval_sup (PP.pull Q.toPP (F i).toAF) d


theorem map (a : strand P Q F p s) (f : Mor R S) :
    strand P Q F (P.map f p) (fun i => Q.map ((F i).map f) (s i)) := by
  obtain ⟨c,rfl,h⟩ := a
  refine ⟨c.map f, c.eval_map P.toPP f, fun i => ?_⟩
  dsimp only
  rw [← h]
  exact c.eval_map (PP.pull Q.toPP (F i).toAF) f

theorem pre (a : strand P Q F p s) (f : Mor S R) :
    strand P Q F (P.pre f p) (fun i => Q.pre ((F i).map f) (s i)) := by
  obtain ⟨c,rfl,h⟩ := a
  refine ⟨c.pre f, c.eval_pre P.toPP f, fun i => ?_⟩
  dsimp only
  rw [← h]
  exact c.eval_pre (PP.pull Q.toPP (F i).toAF) f


lemma whisker (a : strand P Q F p s) (X : A) :
    strand P Q F (P.ten.cyl (J X) p)
      (fun i => Q.map ((F i).move R X).hom (Q.ten.cyl (j X) (s i))) := by
  obtain ⟨c,rfl,h⟩ := a
  refine ⟨c.push (tRight (J X)), ((P.ten.cylHom (J X)).app_eval c).symm, fun i => ?_⟩
  have n {R S} (f : Mor R S) :
      ((F i).map f ▷ₐ j X) ≫ₐ ((F i).move S X).hom =
        ((F i).move R X).hom ≫ₐ (F i).map (f ▷ₐ J X) := by
    have e := (F i).natural f (aid X)
    change ((F i).map f ⊗ₐ j.map (aid X)) ≫ₐ _ =
      _ ≫ₐ (F i).map (f ⊗ₐ J.map (aid X)) at e
    simpa only [AF.map_aid] using! e
  dsimp only
  rw [← h]
  change Q.pre ((F i).map (c.f ▷ₐ J X)) (Q.map ((F i).map (c.g ▷ₐ J X)) ⊤) =
    Q.map _ (Q.ten.cyl (j X)
      (Q.pre ((F i).map c.f) (Q.map ((F i).map c.g) ⊤)))

  rw [TensorPP.cyl_pre, TensorPP.cyl_map, TensorPP.cyl_top,
    square_pre Q.toPP _ _ (n _), ← Q.toPP.map_seq, n, Q.toPP.map_seq,
    Q.toPP.map_hom_top]


lemma rank
    (hrk : ∀ ⦃X Y⦄ (f : Mor X Y),
      Tendsto (fun i => Q.len.rank ((F i).map f)) U.f (𝓝 (P.len.rank f)))
    (a : strand P Q F p s) :
    Tendsto (fun i => rk (s i)) U.f (𝓝 (rk p)) := by
  obtain ⟨c,rfl,h⟩ := a
  change Tendsto (fun i => Q.len (s i)) U.f (𝓝 (P.len (c.eval P)))
  rw [P.len.eval]
  refine (((hrk _).sub (hrk _)).add (hrk _)).congr fun i => ?_
  rw [← h]
  exact (RawPP.Length.eval (S := PP.pull Q.toPP _)
    (Q.len.pull (F i).toAF) c).symm

lemma via (a : strand P Q F p s) (e : ∀ i, s i = t i) :
    strand P Q F p t := funext e ▸ a

end strand

variable {P Q F} {R : C} (h : P.mass R = 1) (m : ∀ i, Q.mass (F i R) = 1)

lemma move_natural (i) {X Y : A} (f : Mor X Y) :
    F i R ◁ₐ j.map f ≫ₐ ((F i).move R Y).hom =
      ((F i).move R X).hom ≫ₐ (F i).map (R ◁ₐ J.map f) := by
  have e := (F i).natural (aid R) f
  rw [AF.map_aid] at e
  exact e


lemma weave_cyl {X} {p : P.pred (R ⊗ₒ J X)} {q : ∀ i, Q.pred (F i R ⊗ₒ j X)}
    (Y) (a : strand P Q F p (fun i => Q.map ((F i).move R X).hom (q i))) :
    strand P Q F ((cell P J h).ten.cyl Y (X := X) p)
      (fun i => Q.map ((F i).move R (X ⊗ₒ Y)).hom
        ((cell Q j (m i)).ten.cyl Y (X := X) (q i))) := by
  rw [cell_cyl]
  refine strand.via (strand.map (a.whisker Y) _) fun i => ?_
  have d := (F i).assoc R X Y
  change (((F i).move R X).hom ⊗ₐ j.map (aid Y)) ≫ₐ _ = _ at d
  rw [j.map_aid] at d
  rw [TensorPP.cyl_map, cell_cyl, ← Q.toPP.map_seq, ← Q.toPP.map_seq]
  rw [← Q.toPP.map_seq]
  exact congrArg (fun g => Q.map g _) d

lemma weave_code (b : Mor R R) :
    strand P Q F (code P J b)
      (fun i => Q.map ((F i).move R (fork A)).hom (code Q j ((F i).map b))) := by
  refine ((strand.bot P Q F).pre (key J b)).via fun i => ?_
  have e :
      key j ((F i).map b) ≫ₐ ((F i).move R (tUnit A)).hom =
        ((F i).move R (fork A)).hom ≫ₐ (F i).map (key J b) := by
    rw [key, key, Mor.sub_seq, AF.map_sub, Mor.seq_sub]
    exact congrArg₂ _ ((F i).natural b bip.fst) (move_natural i bip.snd)
  exact (square_pre Q.toPP _ _ e ⊥ |>.trans (congrArg _ (Q.toPP.map_bot _))).symm


def weave
    (free : P.Free)
    (hrk : ∀ ⦃X Y⦄ (f : Mor X Y),
      Tendsto (fun i => Q.len.rank ((F i).map f)) U.f (𝓝 (P.len.rank f))) :
    Weft U (cell P J h) (fun i => cell Q j (m i)) where
  link {X} p q := strand P Q F p (fun i => Q.map ((F i).move R X).hom (q i))
  has {X} p := by
    obtain ⟨c,e⟩ := free.exists_eval (p : P.pred (R ⊗ₒ J X))
    exact ⟨fun i => Q.map ((F i).move R X).inv (c.eval (Q.toRawPP.pull (F i).toAF)),
      c,e, fun i => (Q.toPP.map_hom_inv ..).symm⟩
  top := (strand.top P Q F).via fun _ => (Q.toPP.map_hom_top _).symm
  bot := (strand.bot P Q F).via fun _ => (Q.toPP.map_bot _).symm
  inf a b := (strand.inf a b).via fun _ => (Q.toPP.map_hom_inf ..).symm
  sup a b := (strand.sup a b).via fun _ => (Q.toPP.map_sup ..).symm
  pre f a := (strand.pre a (R ◁ₐ J.map f)).via fun i =>
    (square_pre Q.toPP _ _ (move_natural i f) _).symm
  map f a := (strand.map a (R ◁ₐ J.map f)).via fun i =>
    ((Q.toPP.map_seq ..).symm.trans (congrArg (fun g => Q.map g _)
      (move_natural i f).symm)).trans (Q.toPP.map_seq ..)
  cyl Y := weave_cyl h m Y
  rank a := (strand.rank hrk a).congr fun _ => Q.toRankPP.rk_map_hom _ _


public theorem expose
    (free : P.Free)
    (hrk : ∀ ⦃X Y⦄ (f : Mor X Y),
      Tendsto (fun i => Q.len.rank ((F i).map f)) U.f (𝓝 (P.len.rank f))) :
    ∃ w : Weft U (cell P J h) (fun i => cell Q j (m i)),
      ∀ b, w.link (label P J h b) (fun i => label Q j (m i) ((F i).map b)) :=
  ⟨weave h m free hrk, fun b => weave_code b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pins

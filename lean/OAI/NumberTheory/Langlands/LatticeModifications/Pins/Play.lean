module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Cell
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorPP.PPActive
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Active readings from a cell

The PP code goes over to the graph of an active endomorphism. Readings of
test words compute exactly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open CategoryTheory.Langlands

open scoped Ac
open Probability.Langlands.Amal

variable {A C D : Ac.{0}} [Tensor A] [Tensor C] {Λ : Type} {R : C}

lemma action_shift (J : TFun A C) (a : Mor R R) {X Y} (f : Mor X Y) (Z) :
    (a ⊗ₐ J.map f) ▷ₐ J Z ≫ₐ ((panelAct J).assoc R Y Z).hom =
      ((panelAct J).assoc R X Z).hom ≫ₐ a ⊗ₐ J.map (f ▷ₐ Z) := by
  have e := (panelAct J).assoc_nat a f (aid Z)
  change (_ ⊗ₐ J.map (aid Z)) ≫ₐ _ = _ at e
  rw [J.map_aid] at e
  exact e

def equation (J : TFun A C) (a : Mor R R) (L : AF A A) :
    Mor (R ⊗ₒ J (L (fork A))) (R ⊗ₒ J (L (tUnit A))) :=
  a ⊗ₐ J.map (L.map bip.fst) - R ◁ₐ J.map (L.map bip.snd)


lemma lifted_code (J : TFun A C) (P : WireSys C) (h : P.mass R = 1)
    (a : Mor R R) (X : A) :
    (cell P J h).ten.cyl X (label P J h a) =
      P.pre (equation J a (tRight X)) ⊥ := by
  have e :
      key J a ▷ₐ J X ≫ₐ ((panelAct J).assoc R (tUnit A) X).hom =
        ((panelAct J).assoc R (fork A) X).hom ≫ₐ equation J a (tRight X) := by
    rw [key, sub_tMap, Mor.sub_seq, action_shift, action_shift, ← Mor.seq_sub]
    rfl
  rw [cell_cyl, label, code, TensorPP.cyl_pre, TensorPP.cyl_bot,
    square_pre P.toPP _ _ e, P.toPP.map_bot]

public abbrev atCell (J : TFun A C) (i : AF C D) (R : C) :=
  J.toAF.seq ((tLeft R).seq i)

variable [Abel D]

lemma equation_graph (J : TFun A C) (i : AF C D) (a : Mor R R) (L : AF A A) :
    (i.map (equation J a L)).pull ⊥ =
      (L.seq (atCell J i R)).graphSb (X := tUnit A) (Y := tUnit A)
        (i.map (a ▷ₐ J (L (tUnit A)))) := by
  rw [equation, ← wl_seq_wr, i.map_sub, i.map_seq]
  ext v
  rw [Mor.mem_pull, Sb.mem_bot, Mor.sub_apply, sub_eq_zero, Mor.seq_apply]
  exact .rfl


public lemma key_graph (J : TFun A C) (i : AF C D) (a : Mor R R) :
    (i.map (key J a)).pull ⊥ =
      (atCell J i R).graphSb (X := tUnit A) (Y := tUnit A)
        (i.map (a ▷ₐ J (tUnit A))) :=
  equation_graph J i a (.id _)

variable [Tensor D] [Measured D] [TensorMeasured D]
    {E : Ac.{0}} [Abel E] [Measured E] {F : AF A E}
    {J : TFun A C} {i : TFun C D}

variable (T : TensorPP F.pp.toRawPP) (h : i.wireSys.mass R = 1)
    (m : (atCell J i.toAF R).pp.Hom F.pp)

def act {X Y : A} (g : Mor (R ⊗ₒ J X) (R ⊗ₒ J Y)) : Mor (F X) (F Y) :=
  m.mapWire (X := X) (Y := Y) (i.map g)

section
omit [Measured D] [TensorMeasured D] [Measured E]

lemma act_seq {X Y Z : A} (g : Mor (R ⊗ₒ J X) (R ⊗ₒ J Y)) (f : Mor _ (R ⊗ₒ J Z)) :
    act m (g ≫ₐ f) = act m g ≫ₐ act m f := by
  rw [act, i.map_seq, m.mapWire_seq]
  rfl


lemma act_map {X Y} (f : Mor X Y) :
    act m (R ◁ₐ J.map f) = F.map f :=
  m.mapWire_map f

lemma act_sum {X Y} {ι : Type} [Fintype ι] (g : ι → Mor (R ⊗ₒ J X) (R ⊗ₒ J Y)) :
    act m (∑ l, g l) = ∑ l, act m (g l) := by
  let e : Mor (R ⊗ₒ J X) (R ⊗ₒ J Y) →+ Mor (F X) (F Y) :=
    AddMonoidHom.mk' (act m) fun a b => by
      rw [act, AF.map_add, m.mapWire_add]
      rfl
  exact map_sum e _ _

def hit (a : Mor R R) : Mor (F (tUnit A)) (F (tUnit A)) :=
  act m (a ▷ₐ J (tUnit A))

lemma hit_word (a : Λ → Mor R R) (w : List Λ) :
    (⟨_, fun l => hit m (a l)⟩ : Tuple Λ E).word w =
      hit m ((⟨R,a⟩ : Tuple Λ C).word w) := by
  induction w with
  | nil =>
    rw [Tuple.word, Tuple.word, hit, tMap_aid]
    simpa only [AF.map_aid, tMap_aid] using! (act_map m (aid (tUnit A))).symm
  | cons l w ih =>
    rw [Tuple.word, Tuple.word, ih]
    conv_rhs => rw [hit, wr_seq, act_seq]
    rfl

end


section
omit [Measured E]

lemma graph_hit (a : Mor R R) :
    m.wireSb (X := fork A) (label i.wireSys J h a) = F.graphSb (hit m a) := by
  change m.wireSb (X := fork A) ((i.map (key J a)).pull ⊥) = _
  rw [key_graph, m.wireSb_graph]
  rfl

variable (c : (cell i.wireSys J h).ten.Compat T m)
include c

lemma wr_hit (a : Mor R R) (X : A) :
    T.active.wr (hit m a) X = act m (a ▷ₐ J (tUnit A ⊗ₒ X)) := by
  apply (((tRight X).seq F).graphSb_inj (X := tUnit A) (Y := tUnit A)).mp
  rw [← T.cyl_graph, ← graph_hit h m]
  have e :
      ((tRight X).seq (atCell J i.toAF R)).graphSb (X := tUnit A) (Y := tUnit A)
        (i.map (a ▷ₐ J (tUnit A ⊗ₒ X))) =
      (cell i.wireSys J h).ten.cyl X (label i.wireSys J h a) := by
    rw [lifted_code]
    exact (equation_graph J i.toAF a (tRight X)).symm
  rw [act, ← m.wireSb_graph_seq, e]
  exact (c X _).symm

lemma spread_hit (a : Mor R R) (X : A) :
    spread T.active (hit m a) X = act m (a ▷ₐ J X) := by
  rw [spread, wr_hit T h m c, ← act_map m, ← act_map m,
    ← act_seq, ← act_seq, wr_seq_wl, tMap_seq_tMap, ← J.map_seq,
    IsoA.inv_hom, Mor.aid_seq, J.map_aid]


lemma play_hit (a : Λ → Mor R R)
    {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    play T.active (fun l => hit m (a l)) w f =
      act m ((⟨R,a⟩ : Tuple Λ C).test J w f) := by
  rw [play, Tuple.test, act_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hit_word, spread_hit T h m c, ← act_map m, ← act_seq, wr_seq_wl]

end

/-- Reading in an active abelian model. -/
public theorem cell_play (c : (cell i.wireSys J h).ten.Compat T m)
    (r : ∀ {X} (p : Sb (i (R ⊗ₒ J X))),
      (len E).sb (m.wireSb (X := X) p) = (len D).sb p)
    (a : Λ → Mor R R) :
    ∃ u, (∀ l, m.wireSb (X := fork A) (label i.wireSys J h (a l)) =
        F.graphSb (X := tUnit A) (Y := tUnit A) (u l)) ∧
      ∀ {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y),
        (len E).rk (play T.active u w f) =
          (len D).rk (i.map ((⟨R,a⟩ : Tuple Λ C).test J w f)) := by
  refine ⟨_, fun l => graph_hit h m (a l), ?_⟩
  intro ι _ w X Y f
  rw [play_hit T h m c, act, Length.rk, Length.rk, ← Mor.push_top,
    ← m.wireSb_top (X := X), ← m.wireSb_push, Mor.push_top]
  exact r _

end OAI.NumberTheory.Langlands.LatticeModifications.Pins

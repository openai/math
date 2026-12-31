module

public import OAI.NumberTheory.Langlands.Low.Door.Decode
public import OAI.NumberTheory.Langlands.Cloud.CoreLift
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.LatticeModifications.LowGadget

/-! # Recenter the passive bundle functor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] {F : TFun A.N (FB C)}
  {d : ℝ}
  (L : Door A F)

lemma lift_exists {X Y : A.N} (f : A.W.Mat X Y) (hf : A.R.stored.Supports ⊥ f) :
    ∃ g, ∀ d hd, L.Arrow hd ((win d).map g) (A.W.coeff f d) := by
  have ex (d) : ∃ p, ∀ hd, L.Arrow hd p (A.W.coeff f d) := by
    by_cases hd : 0 < d
    · obtain ⟨p,h⟩ := L.decode_arrow hd (A.R.supports_coeff hf d)
      exact ⟨p, fun _ => h⟩
    · exact ⟨0, fun h => False.elim (hd h)⟩
  choose g hg using ex
  refine ⟨FB.mkMor g ?_, hg⟩
  intro d e h
  obtain hd|hd := lt_or_ge 0 d
  · let p : AT (eval F e).toAF (eval F d).toAF :=
      ⟨fun X => down (F X) h, fun f => (down_nat (F.map f) h).symm⟩
    let q : AT (A.W.eval e) (A.W.eval d) := ⟨A.W.down h, A.W.down_nat h⟩
    exact (p.graphSb_inc ..).mp
      (((L.down_push hd h (hg e _).pair).le (hg d hd).pair).mp
        ((q.graphSb_inc ..).mpr (A.W.coeff_down f h).symm))
  · exact Mor.ext fun _ => (el_win_of_nonpos _ hd _).trans (el_win_of_nonpos _ hd _).symm

omit [Wires.ExtensionKit] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
lemma ext_positive {X Y : FB C} {f g : Mor X Y}
    (h : ∀ d, 0 < d → (win d).map f = (win d).map g) : f = g := by
  refine FB.ext fun d => ?_
  obtain hd|hd := lt_or_ge 0 d
  · exact h d hd
  · exact Mor.ext fun _ => (el_win_of_nonpos _ hd _).trans (el_win_of_nonpos _ hd _).symm

variable {X Y : A.center.N}

def decode (f : Mor X Y) : Mor (F (A.decenter X)) (F (A.decenter Y)) :=
  (L.lift_exists _ (A.R.stored.supports_coeArrow f)).choose

lemma arrow_decode (f : Mor X Y) (hd : 0 < d) :
    L.Arrow hd ((win d).map (L.decode f)) ((A.center.W.eval d).map f) :=
  (L.lift_exists _ (A.R.stored.supports_coeArrow f)).choose_spec d hd

def lift (L : Door A F) : A.CoreLift F where
  arr := L.decode
  wire f := ext_positive fun d hd =>
    ((L.arrow_decode _ hd).eq (L.wire hd f)).mp rfl
  seq f g := ext_positive fun d hd =>
    (L.arrow_decode f hd).seq_eq (L.arrow_decode g hd) (L.arrow_decode _ hd)
  add f g := ext_positive fun d hd =>
    (L.arrow_decode f hd).add_eq (L.arrow_decode g hd) (L.arrow_decode _ hd)
  wr {X Y} f Z := ext_positive fun d hd => by
    have w := L.arrow_decode (f ▷ₐ Z) hd
    change L.Arrow _ _ (A.W.coeff (A.R.stored.coeArrow (f ▷ₐ Z)) d) at w
    erw [A.R.stored.coeArrow_wr,A.R.coeff_wr] at w
    erw [AF.map_seq,AF.map_seq, (L.arrow_decode f hd).wr_eq (A.decenter Z) w]
    exact ((gadget F hd).mul_wr ((win d).map (L.decode f)) (A.decenter Z)).symm

@[instance_reducible] def recenter : TFun A.center.N (FB C) := L.lift.tf

lemma seq_recenter : A.intoCenter.F.seq L.recenter = F := L.lift.seq_tf

end OAI.NumberTheory.Langlands.Low.Door

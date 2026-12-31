module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungPointCell
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SquareRank

/-!
# Obstruction functoriality for endomorphisms
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG}
variable {f : Mor X X} {g : Mor Y Y} {h : Mor Z Z}

abbrev cut (f : Mor X X) := (W L X).domain (W L X) (L.downArrow f)

abbrev due (f : Mor X X) := (cut L f).quot

private abbrev up (φ : Mor (W L X).obj (W L Y).obj) : Mor X Y :=
  L.liftArrow ((W L X).map (W L Y) φ)

private def Tick (f : Mor X X) (g : Mor Y Y) (i : Mor X Y)
    (τ : Mor (due L f) (due L g)) : Prop :=
  ∃ φ, up L φ = i ∧ (cut L f).proj ≫ₐ τ = φ ≫ₐ (cut L g).proj



omit [SecondCountableTopology T.K] in
private theorem tick_zero : Tick L f g 0 0 :=
  ⟨0, by rw [up,Bundle.map_zero,L.liftArrow_zero], by simp⟩

omit [SecondCountableTopology T.K] in
private theorem tick_id : Tick L f f (aid _) (aid _) :=
  ⟨aid _, by rw [up,Bundle.map_aid,L.liftArrow_aid], by simp⟩

variable {L} {i : Mor X Y} {τ : Mor (due L f) (due L g)}

omit [SecondCountableTopology T.K] in
private theorem Tick.add {j σ} (x : Tick L f g i τ) (y : Tick L f g j σ) :
    Tick L f g (i+j) (τ+σ) := by
  obtain ⟨a,rfl,he⟩ := x
  obtain ⟨b,rfl,ne⟩ := y
  exact ⟨a+b,by rw [up,Bundle.map_add,L.liftArrow_add],by rw [Mor.seq_add,Mor.add_seq,he,ne]⟩

omit [SecondCountableTopology T.K] in
private theorem Tick.seq {j σ} (x : Tick L f g i τ) (y : Tick L g h j σ) :
    Tick L f h (i ≫ₐ j) (τ ≫ₐ σ) := by
  obtain ⟨a,rfl,he⟩ := x
  obtain ⟨b,rfl,ne⟩ := y
  exact ⟨a ≫ₐ b,by rw [up,Bundle.map_seq _ (W L Y),L.liftArrow_seq],
    by rw [← Mor.seq_assoc,he,Mor.seq_assoc,Mor.seq_assoc,ne]⟩



omit [SecondCountableTopology T.K] in
private theorem Tick.same {j σ} (x : Tick L f g i τ) (y : Tick L f g j σ) (eq : i = j) :
    τ = σ := by
  obtain ⟨a,rfl,he⟩ := x
  obtain ⟨b,rfl,ne⟩ := y
  have := Bundle.map_injective _ _ (L.liftArrow_injective eq)
  apply (cut L f).proj_epic.cancel.mp
  rw [he,ne,this]

private theorem tick_exists (hf : (s L).rat f) (hg : (s L).rat g)
    (hi : (s L).Clear i) (sq : i ≫ₐ g = f ≫ₐ i) :
    ∃ τ, Tick L f g i τ := by
  change L.WireRat f at hf
  change L.WireRat g at hg
  obtain ⟨φ,-,rfl⟩ := hi.rat
  obtain ⟨a,rfl⟩ := (clear_lift ..).mp hi
  have t : a.Sends (cut L f) (cut L g) := by
    rw [Mor.sends_iff_push]
    refine (hf.down.square_le hg.down (i := a) (j := a) (L.liftArrow_injective ?_)).1
    rw [L.liftArrow_seq,L.liftArrow_seq,hg.lift_down,hf.lift_down,sq]
  exact ⟨t.onQuot,a,rfl,t.proj_onQuot⟩



variable [L.CoreScores]

theorem due_bip (hf : (s L).rat f) (hg : (s L).rat g) :
    Nonempty (IsoA (due L (bip.map f g)) (bip (due L f) (due L g))) := by
  have rt : (s L).rat (bip.map f g) := by
    have : bip.map f g =
        (bip.fst ≫ₐ f ≫ₐ bip.inl) + (bip.snd ≫ₐ g ≫ₐ bip.inr) := by
      apply bip.ext_out <;> simp [Mor.seq_add]
    rw [this]
    exact rat_add
      (rat_seq (L.wires.clear_fst ..).rat (rat_seq hf (L.wires.clear_inl ..).rat))
      (rat_seq (L.wires.clear_snd ..).rat (rat_seq hg (L.wires.clear_inr ..).rat))
  obtain ⟨p,hp⟩ := tick_exists rt hf (L.wires.clear_fst ..) (by simp)
  obtain ⟨q,hq⟩ := tick_exists rt hg (L.wires.clear_snd ..) (by simp)
  obtain ⟨i,hi⟩ := tick_exists hf rt (L.wires.clear_inl ..) (by simp)
  obtain ⟨j,hj⟩ := tick_exists hg rt (L.wires.clear_inr ..) (by simp)
  refine ⟨bip.lift p q,bip.desc i j,?_,?_⟩
  · rw [bip.lift_desc]
    exact ((hp.seq hi).add (hq.seq hj)).same (tick_id L) (bip.total ..)
  · have a := (hi.seq hp).same (tick_id L) (by simp)
    have b := (hi.seq hq).same (tick_zero L) (by simp)
    have c := (hj.seq hq).same (tick_id L) (by simp)
    have d := (hj.seq hp).same (tick_zero L) (by simp)
    apply bip.ext_out <;> apply bip.ext_in <;> simp [a,b,c,d]


theorem due_conj (hf : (s L).rat f) (e : IsoA X Y) (he : (s L).Clear e.hom) :
    Nonempty (IsoA (due L (e.inv ≫ₐ f ≫ₐ e.hom)) (due L f)) := by
  have ci := L.wires.clear_inv he
  have rt := rat_seq ci.rat (rat_seq hf he.rat)
  obtain ⟨a,ha⟩ := tick_exists rt hf ci (by simp)
  obtain ⟨b,hb⟩ := tick_exists hf rt he (by simp)
  exact ⟨a,b,(ha.seq hb).same (tick_id L) e.inv_hom,
    (hb.seq ha).same (tick_id L) e.hom_inv⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

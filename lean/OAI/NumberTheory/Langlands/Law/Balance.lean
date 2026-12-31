module

public import OAI.NumberTheory.Langlands.Law.ShiftCalc
public import OAI.NumberTheory.Langlands.Law.Swap.Stereo
import OAI.CategoryTheory.Langlands.BoxAc.LawBox
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Local orbit laws + shift invariance imply compatibility

Apply PP exchange between internal and external action, with
fixed inner and outer positions. The vertex orbit law carries
the exchange relation with its estimates. All natural arrow
actions preserve that relation. This compares two ways of
computing a rank after shifts; both invariant.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac
open Swap

variable {C A B : Ac.{0}} [Tensor A] [Tensor B]

variable (F : AF C B) (j : TFun A B) (S : ActionA C A) {x : C}

private abbrev table (x : C) : AF (bx A A) B :=
  BoxAc.lift ((tensorBi B).pre ((S.left x).seq F) j.toAF)

private def knob (p : Mor x x) : AT (table F j S x) (table F j S x) :=
  BoxAc.extend ((tensorBi B).preAT ((S.leftAT p).post F) (.id _))

private theorem knob_seq (p : Mor x x) {a b : A} (f : Mor a a) (g : Mor b b) :
    (knob F j S p).app (packet a b) ≫ₐ (table F j S x).map ((BoxAc.box A A).map f g) =
      F.map (S.map p f) ⊗ₐ j.map g := by
  change (F.map (S.map p (aid a)) ⊗ₐ aid _) ≫ₐ F.map (S.map (aid x) f) ⊗ₐ j.map g = _
  rw [← tMap_seq, ← F.map_seq, ← S.map_seq,Mor.seq_aid,Mor.aid_seq,Mor.aid_seq]

variable [Abel A] [Measured A] [Abel B] [Measured B]

private theorem rate (hit : BalancedAt S (observe F j.toAF) x)
    {u v : bx A A} (a : Mor u v) :
    (len B).rk ((table F j S x).map a) =
      len B (F x) * (len A).rk ((boxTensor A).map a) := by
  obtain ⟨t,h⟩ := BoxAc.exists_test a
  rw [h.rk,h.rk]
  rw [BalancedAt,observe_mass] at hit
  exact congrFun hit t

variable {H : A} {n : ℕ} (p : Fin n → Mor x x) (q : Fin n → Mor H H)
  {S} (hj : j.toAF.Scales 1) (shift : InvariantShift S (observe F j.toAF))

private abbrev test : Test C A := ⟨n,⟨_,_,p⟩,⟨_,_,q⟩⟩

private abbrev reading (S : ActionA C A) (l r : A) (s : Bool) :=
  (len B).rk (∑ i, (knob F j S (p i)).app (desk H l r) ≫ₐ
    (table F j S x).map (dial l r (q i) s))

variable [TensorMeasured B] {l r : A}

include hj shift in
private theorem red (hl : 0 < len A l) :
    reading F j p q S l r false = len A (H ⊗ₒ r) * (len A l *
      (len B).rk (F.map ((test p q).pair S))) := by
  simp only [reading,dial,knob_seq,j.map_aid]
  rw [← amp_internal F j shift _ hl, ← hj.len_eq (H ⊗ₒ r),
    ← (tRight_scales _).rk_mul]
  rw [Test.pair,Fmt.pair,F.map_sum,AF.map_sum]
  rfl

include hj shift in
private theorem blue (hl : 0 < len A (H ⊗ₒ l)) :
    reading F j p q S l r true =
      len A (H ⊗ₒ l) * (len A r * observe F j.toAF (test p q)) := by
  simp only [reading,dial,knob_seq]
  rw [← amp_external F j hj]
  exact congrFun (shift _ hl) ((test p q).map (.id _) (tRight r))

variable [TensorMeasured A] [QLinear A] [Swap.API]
  (hs : HasSeed A) (hit : BalancedAt S (observe F j.toAF) x) (hp : 0 < len A H)

include hj shift hs hit hp

private theorem exactness : observe F j.toAF (test p q) =
    (len B).rk (F.map ((test p q).pair S)) := by
  let e := observe F j.toAF (test p q)
  let i := (len B).rk (F.map ((test p q).pair S))
  let K := ((Fintype.card (Fin n) : ℝ) + 2) * len B (F x) * len A H
  have bound (ε : ℝ) (he : 0 < ε) : |i-e| ≤ ε*K := by
    obtain ⟨l,r,hl,hr,V,h⟩ := stereo hs hp q he
    have d := (h.scale ((len B).nonneg _) (rate F j S hit)).compare
      (fun i => knob F j S (p i))
    change |reading _ _ _ _ _ _ _ _ - reading _ _ _ _ _ _ _ _| ≤ _ at d
    have a := mul_pos hp hl
    rw [red F j p q hj shift hl, blue F j p q hj shift (by rwa [len_tObj]),len_tObj,len_tObj] at d
    change |len A H * len A r * (len A l * i) - len A H * len A l * (len A r * e)| ≤ _ at d
    apply le_of_mul_le_mul_left _ (mul_pos a hr)
    rw [← abs_of_pos (mul_pos a hr), ← abs_mul, abs_of_pos (mul_pos a hr)]
    exact (le_of_eq (congrArg abs (by ring))).trans
      (d.trans_eq (by unfold K; ring))
  have t : |i-e| ≤ 0*K :=
    (isClosed_le continuous_const (continuous_id.mul continuous_const)).closure_subset
      (closure_mono (show Set.Ioi (0 : ℝ) ⊆ {x | |i-e| ≤ x*K} from fun x hx => bound x hx)
        (show (0 : ℝ) ∈ _ by rw [closure_Ioi]; exact Set.self_mem_Ici))
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at t
  exact t.symm

omit hj shift hit hp

public theorem shiftBalance [Calc] : ShiftBalance A := by
  intro D S L h shift hit
  obtain ⟨E,_,_,_,_,j,F,hj,rfl⟩ := Calc.represent h
  refine ⟨h,end_balanced _ _ (fun hp _ p q => ?_)⟩
  exact exactness F j p q hj shift hs (hit _) hp

end OAI.NumberTheory.Langlands.Law


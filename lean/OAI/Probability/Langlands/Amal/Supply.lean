module

public import OAI.Probability.Langlands.Amal.GradeFilter
public import OAI.Probability.Langlands.Amal.Resolve
import OAI.Probability.Langlands.Amal.CleanWord
import OAI.Probability.Langlands.Amal.Tuple.Filtered
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.CategoryTheory.Langlands.SwapRight
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ActionA.Functor
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Pin output
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

attribute [local instance_reducible] Tuple.map Tuple.right
namespace Tuple

open CategoryTheory.Langlands

variable {Λ : Type} {A B D : Ac.{0}} {ι : Type} [Fintype ι]

theorem word_of_map (x : Tuple Λ B) (F : AF B D) (w) :
    (x.map F).word w = F.map (x.word w) := by
  induction w <;> simp [word, *, F.map_seq] <;> rfl

theorem word_inter {x y : Tuple Λ B} {a} (h : x.Inter y a) (w) :
    x.word w ≫ₐ a = a ≫ₐ y.word w := by
  induction w with
  | nil => simp [word]
  | cons l w ih => rw [word,word,Mor.seq_assoc,ih,← Mor.seq_assoc,h,Mor.seq_assoc]

variable [Tensor A] [Tensor B] [Tensor D] {X Y : A}
variable (j : TFun A B) (w : ι → List Λ) (f : ι → Mor X Y)

open ActionA

theorem test_mod [Abel D] [Measured D] (k : TFun A D)
    (F : ModFun ((regular B).restrict j) ((regular D).restrict k))
    (x : Tuple Λ B) :
    (len D).rk (F.map (x.test j w f)) = (len D).rk ((x.map F.toAF).test k w f) := by
  symm
  apply rk_iso (F.move _ _) (F.move _ _)
  rw [test,test,F.map_sum,Mor.seq_sum,Mor.sum_seq]
  exact Finset.sum_congr rfl fun i _ => by rw [word_of_map]; exact F.natural _ (f i)

variable [Abel B] [Measured B]

theorem test_same {x y : Tuple Λ B} (h : x.Same y) :
    (len B).rk (x.test j w f) = (len B).rk (y.test j w f) := by
  obtain ⟨e,he⟩ := h
  apply rk_iso ((tRight (j X)).iso e) ((tRight (j Y)).iso e)
  change _ ≫ₐ e.hom ▷ₐ j Y = e.hom ▷ₐ j X ≫ₐ _
  rw [test,test,Mor.seq_sum,Mor.sum_seq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [tMap_seq_tMap,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid,word_inter he]

theorem test_right [TensorMeasured B] (x : Tuple Λ B) (P : B) (h : len B P = 1) :
    (len B).rk ((x.right P).test j w f) = (len B).rk (x.test j w f) := by
  apply Eq.trans (b := (len B).rk ((x.test j w f) ▷ₐ P))
  · apply rk_iso (tSwapRight ..) (tSwapRight ..)
    rw [test,test,sum_tMap,Mor.seq_sum,Mor.sum_seq]
    exact Finset.sum_congr rfl fun i _ => by
      unfold right
      rw [word_of_map]; exact tSwapRight_nat (x.word (w i)) (aid P) _
  · rw [rk_tensor_map,Length.rk_aid,h,mul_one]

end Tuple

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A]
variable {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y)

def slotArrow : Arr Rtr X Y := ∑ i, atom (Rotor.tag 0 (w i)) (f i)

open Words ActionA
local notation "C" => Words Λ ℕ A

namespace Env

omit [Abel A] [Measured A] [Tensor A] in
theorem word_slot (T : Env Rtr A) (k w) :
    (T.slot k).word w = T.act (Rotor.tag k w) := by
  induction w with
  | nil => rw [Rotor.tag_nil,one]; rfl
  | cons l w ih => rw [Tuple.word,ih,← List.singleton_append,Rotor.tag_append,mul]; rfl

variable (W : World A)

set_option backward.isDefEq.respectTransparency.types false in
theorem rk_slot (T : Env Rtr W.B) :
    T.rk W (slotArrow w f) = (len W.B).rk ((T.slot 0).test W.j w f) := by
  unfold rk eval slotArrow Tuple.test
  rw [AF.map_sum]
  simp only [word_slot,evalAF_map,eval_atom]

variable (T : Env (Slots Λ ℕ) W.B)

@[instance_reducible] def readingMod :
    ModFun ((regular C).restrict includeBase) ((regular W.B).restrict W.j) :=
  flatMod.seq (T.evalMod W.j)

theorem gen_same (c : ℕ) :
    ((gen c).map (T.reading W)).Same ((T.letter c).right (W.j (tUnit A))) := by
  refine ⟨.refl _,fun l => ?_⟩
  rw [IsoA.refl_hom,Mor.aid_seq,Mor.seq_aid]
  change T.eval W.j (strip _) = _
  rw [strip_gen,eval_atom,W.j.map_aid (tUnit A)]
  rfl

theorem passive_same (c : ℕ) (U : C) :
    ((T.letter c).right (W.j (tUnit A ⊗ₒ coeffOf U))).Same
      (((gen c).right U).map (T.reading W)) := by
  let V := tUnit A ⊗ₒ coeffOf U
  let i : IsoA (Alg.obj S V) (Alg.obj S V) := flatMul.app (gen (Λ := Λ) c).obj U
  refine ⟨(T.evalAF W.j).iso i,fun l => ?_⟩
  have e : zip (strip ((gen c).op l)) (strip (aid U)) ≫ₐ i.hom =
      i.hom ≫ₐ strip ((gen c).op l ▷ₐ U) := flatMul.natural ((gen c).op l) (aid U)
  rw [strip_gen,strip_aid,aid_eq,zip_atom,map_one,mul_one,tMap_aid (tUnit A) (bar U).b] at e
  apply congrArg (T.eval W.j) at e
  erw [eval_seq,eval_seq,eval_atom,W.j.map_aid V] at e
  unfold ev at e
  rw [place_single,Rotor.place_tag] at e
  exact e

theorem rk_gen [TensorMeasured A] (c : ℕ) :
    (len W.B).rk ((T.reading W).map ((gen c).test includeBase w f)) =
      T.rk W (push (single c) (slotArrow w f)) := by
  rw [rk_push,rk_slot]
  refine (Tuple.test_mod includeBase w f W.j (T.readingMod W) _).trans
    ((Tuple.test_same _ _ _ (T.gen_same W c)).trans (Tuple.test_right _ _ _ _ _ ?_))
  exact (W.scales.len_eq _).trans (len_tUnit A)

end Env

open Filter MeasureTheory
open scoped Topology

variable [TensorMeasured A]

namespace Stock

variable {W : World A} {s : Stock Λ W} {x : Tuple Λ W.B}

theorem test_pin (h : s.Marks x) :
    s.pin.rk W (slotArrow w f) = (len W.B).rk (x.test W.j w f) := by
  obtain ⟨hx,P,e⟩ := h
  rw [Env.rk_slot, ← Tuple.test_same _ _ _ e, Tuple.test_right]
  have l : len W.B (x.obj ⊗ₒ P) = 1 := e.len_eq.trans s.pin_mass
  rwa [len_tObj,hx,one_mul] at l

theorem kit (h : s.Marks x) (l : s.Resolution) (U : Ultrafilter (Recipe Λ ℕ A))
    (hu : ∀ {X Y : A} (f : Arr S X Y),
      Tendsto (fun r => (grade W r s.fixed).rk W f) U (𝓝 (l.pure.rk l.V f))) :
    Supply W.j x := by
  refine ⟨s.copy, C, l.V.B, inferInstance, inferInstance, inferInstance,
    includeBase,l.pure.reading l.V, ⟨?_⟩⟩
  exact {
    pure := l.clean.pure_reading
    base f := by rw [Env.rk_reading,strip_base,Env.rk_coeff,l.clean.norm,one_mul]
    len_y := s.copy_len
    z := gen
    battery c := by
      rw [Env.len_reading,l.clean.norm,one_mul]
      exact len_tUnit A
    test_y w _ _ f :=
      ((s.row.rk_slot w f (.self A)).symm.trans (s.replica _)).trans (test_pin w f h)
    test c _ _ w _ _ f := by rw [Env.rk_gen,l.margin,test_pin w f h]
    act := recolor
    act_one := recolor_one
    act_seq σ τ := recolor_seq σ τ
    act_base σ := recolor_base σ
    act_tuple := recolor_gen
    act_rk σ _ _ f := by
      rw [Env.rk_reading,Env.rk_reading,strip_recolor]
      exact l.symmetric ..
    I := Recipe Λ ℕ A
    U := U
    pin r := (grade W r s.fixed).readingMod W
    pin_limit f := hu (strip f)
    pin_len r V := by
      change len _ ((grade W r s.fixed).reading W V) = _
      rw [Env.len_reading,Env.len_reading,grade_mass,s.fixed_mass,l.clean.norm]
    filtered r c V := by
      obtain ⟨P,hP,e⟩ := h.filter r c (W.j (tUnit A ⊗ₒ coeffOf V))
      exact ⟨P, by
        rw [Env.len_reading,l.clean.norm,hP,W.scales.len_eq,len_tObj,len_tUnit]
        rfl, e.post ((grade W r s.fixed).passive_same W c V)⟩
  }

public theorem supply [AllLengths A] (h : s.Marks x) (g : HasGradeSpectrum W s.fixed)
    (c : Compression Λ ℕ A) (c' : Compression Λ Unit A)
    (r : ∀ σ, (s.shower σ c).Rigid) : Supply W.j x := by
  obtain ⟨σ,U,hu⟩ := g
  obtain ⟨l,hl⟩ := s.resolve σ c c' (r σ)
  apply kit h l U
  intro X Y f
  obtain ⟨t,b,e⟩ := exists_test f
  simp only [e]
  apply Tendsto.mul_const
  have hμ : ∫ y, obs t y ∂σ.μ = l.pure.rk l.V t.f := by
    rw [integral_congr_ae (g := fun _ => l.pure.rk l.V t.f) ?_]
    · simp
    filter_upwards [hl] with y hy
    rw [hy,l.pure.obs_law l.V l.clean.norm]
  rw [← hμ]
  exact hu t

end Stock

end OAI.Probability.Langlands.Amal

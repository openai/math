module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jensen.Tests
public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.Rack.Side.SideOps
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Word tests: anchors and necessity
-/

public section

namespace OAI.NumberTheory.Langlands

open BLine Rack Filter

variable {Ω : Type*} {i : Side}

namespace Jensen.Anchor

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {x : Ω → X} {y : Ω → Y} {U V : Set Ω}

lemma mono (h : U ⊆ V) {a} (ha : Anchor U i x a) : Anchor V i x a := by
  induction ha with
  | sample hz => exact sample (h hz) _
  | bound _ _ ia ib => exact bound ia ib

lemma collect {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → X} (h : ∀ z ∈ s, Anchor U i x (f z)) : Anchor U i x (i.collect hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Side.collect_singleton]; exact h _ (by simp)
  | cons a s _ hs ih =>
    simp only [Finset.cons_eq_insert, Side.collect_insert _ hs]
    exact bound (h _ (by simp)) (ih (fun z hz => h z (by simp [hz])))

lemma lift {b} (hb : Anchor U i y b) (R : X → Y → Prop)
    (hs : ∀ z ∈ U, ∀ t, R (shift (x z) t) (shift (y z) t))
    (hm : ∀ {a b a' b'}, R a b → R a' b' → R (i.bound a a') (i.bound b b')) :
    ∃ a, Anchor U i x a ∧ R a b := by
  induction hb with
  | sample hz t => exact ⟨_, sample hz t, hs _ hz t⟩
  | bound _ _ ip iq =>
    obtain ⟨_,hp,kp⟩ := ip
    obtain ⟨_,hq,kq⟩ := iq
    exact ⟨_,bound hp hq,hm kp kq⟩

end Jensen.Anchor

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}

section
variable {g : Gens S Ω} {x : Ω → S A}

lemma Jensen.Word.expr (hx : Word S g x) {H} : Expr S H g x := by
  induction hx with
  | var h => exact .var h
  | mul _ _ ix iy => exact .mul ix iy

variable {J : JensenTest Ω} {t : Finset Ω}

private lemma gap_swap (x y : S A) : gap y x = gap x y + (rk y - rk x) := by
  rw [gap, gap, inf_comm]
  ring

lemma Rack.Joint.test_side (hg : Joint J S g) (hx : In J S g x) (i : Side) (y : S A) :
    i.gap (x J.center) y ≤ J.source (fun z => i.gap (x z) y) := by
  cases i
  · exact hg.test hx y
  simp only [Side.neg_gap]
  simp_rw [gap_swap _ y]
  rw [Mean.add, Mean.sub, Mean.const, hg.rank_word hx]
  exact add_le_add (hg.test hx y) le_rfl

lemma Rack.Joint.orderTest (hg : Joint J S g) (hf : Jensen.FiniteTest J t) (i : Side) :
    Jensen.OrderTest J t S g i := by
  intro _ _ hx _ hh y h
  refine i.gap_nonpos.mp ((hg.test_side (.shift hh hx.expr) i y).trans ?_)
  rw [hf.mean _ (fun _ => 0) (fun z hz => i.gap_eq_zero.mpr (h z hz)), Mean.const]

lemma Jensen.OrderTest.collect (hg : OrderTest J t S g i)
    (ht : t.Nonempty) (hx : Jensen.Word S g x) {h} (hh : h ∈ J.h) :
    i.LE (shift (x J.center) (h J.center)) (i.collect ht (fun z => shift (x z) (h z))) :=
  hg hx hh _ (fun _ hz => i.le_collect ht (fun z => shift (x z) (h z)) hz)

end

namespace Jensen

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U V : Set (BLine K)} {g : Gens S K}

lemma SampleTestOn.mono (h : SampleTestOn S U g i) (hv : V ⊆ U) : SampleTestOn S V g i :=
  fun _ _ hx _ hy p hp => h hx (hy.mono (Set.preimage_mono hv)) p (hv hp)

variable [IsAlgClosed K] [CompleteSpace K]

lemma On.test_side (hg : On S U g) {p} (hp : p ∈ U)
    {x : K → S A} (hx : Expr S (HarmAt p) g x) (i : Side) (y : S A) :
    WPSHAt p (fun z => i.gap (x z) y) := by
  cases i
  · exact hg.test hp hx y
  simp only [Side.neg_gap]
  simp_rw [gap_swap _ y]
  exact (hg.test hp hx y).add ((harmAt_const _).sub
    (hx.harmAt (fun h => hg.rank h _ hp))).wpshAt

lemma On.sampleTestOn (hg : On S U g) (i : Side) : SampleTestOn S U g i :=
  fun _ _ hx _ _ _ hp _ hh => hg.test_side hp (.shift hh hx.expr) i _

end Jensen
end OAI.NumberTheory.Langlands

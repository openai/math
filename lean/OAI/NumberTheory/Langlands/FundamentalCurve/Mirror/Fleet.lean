module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Targeting
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skiff.FleetPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lane.TollLane
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Dial

/-! From leaf targeting to markers at every word. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured N] [Measured C] [TensorMeasured C]
variable [LengthComplete N] [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open scoped Classical
variable {I Λ : Type} {x : I → C}


namespace Fleet

variable (r : Negative S x Λ) (τ : BaseToll Λ) (n : I → ℤ) (W : Bank N)

private abbrev Boat (w : Tree) :=
  ∀ i, Skiff τ w ((r.tray i).s.word w) (n i)

variable {r τ n}
private def Back {w : Tree} (a : Boat r τ n w) :=
  ∀ i, (a i).back W

variable [PhaseLaws]

private def Link {w v : Tree} (a : Boat r τ n w) (b : Boat r τ n v)
    (k : Boat r τ n (w.pair v)) :=
  ∀ i, Skiff.Link (a i) (b i) (k i)


variable {W}
variable [SpaceTensor N]

omit [Space C] [LengthComplete N] [LengthComplete C] [SpaceTensor C] [Wired S]
  [Division] [TorsionData] [UnaryLaws] in
private lemma fleet (h : W.Deep) (a : Boat r τ n .leaf) (ha : Back W a) :
    ∃ b : ∀ w, Boat r τ n w, b .leaf = a ∧ ∀ w v, Link (b w) (b v) (b (w.pair v)) := by
  let B (w : Tree) := {j : Boat r τ n w // Back W j}
  have step (w v : Tree) (k : B w) (j : B v) :
      ∃ z : B (w.pair v), Link k.val j.val z.val := by
    choose z hz hback using fun i => Skiff.linked h (k.property i) (j.property i)
    exact ⟨⟨z,hback⟩,hz⟩
  choose f hf using step
  let b := Tree.rec (motive := B) ⟨a,ha⟩ f
  exact ⟨fun w => (b w).val,rfl,fun w v => hf w v (b w) (b v)⟩

variable (U : UFrame I) {y : I → C}
variable (g : ∀ i, Grading (x i) (y i) (Fin (r.tray i).n))

private def Good {w} (a : Boat r τ n w) :=
  (∀ i j, (a i).Shields ((w.grade (g i)).cut j).ker ∧ (a i).Shields ((w.grade (g i)).cut j).dom) ∧
    ∀ p c, 0 < c → ∀ᶠ i in U.f, (a i).Paid
      (fun j => ((w.grade (g i)).cut j).ker)
      (fun j => ((w.grade (g i)).cut j).dom)
      (r.key i w) p c


variable {U g} [∀ i, NeZero (n i)]
variable [Degree.EnergyAPI.{0}] [SwayLaw] [MixtureLaw]

omit [Abel N] [Measured N] [LengthComplete N] [SpaceTensor N] in
private lemma pair {w v} {a : Boat r τ n w} {b : Boat r τ n v}
    {k : Boat r τ n (w.pair v)} (h : Link a b k)
    (ha : Good U g a) (hb : Good U g b) : Good U g k := by
  constructor
  · intro i
    refine fun j => ?_
    obtain ⟨⟨s,t⟩,rfl⟩ := toLex.surjective j
    erw [Grading.tensor_ker,Grading.tensor_dom]
    exact ⟨(h i).shields (ha.1 i s).1 (ha.1 i s).2 (hb.1 i t).1,
      (h i).shields (ha.1 i s).1 (ha.1 i s).2 (hb.1 i t).2⟩
  intro p c hc
  filter_upwards [ha.2 (p ∘ Lane.fst w v) _ (half_pos hc),
    hb.2 (p ∘ Lane.snd w v) _ (half_pos hc)] with i hi hj
  refine Near.pair ((h i).duet p) hi hj toLex (fun s t => ?_) (fun s t => ?_)
  · erw [Grading.tensor_ker,Grading.tensor_dom]
    exact ⟨sup_comm _ _,sup_comm _ _⟩
  · rw [(Lane.split _ _).deg_eq, Int.cast_add]
    rfl


variable [Random.API] [TorsionLaws]

omit [Measured N] [LengthComplete N] [SpaceTensor N] [SwayLaw] [MixtureLaw] in
private lemma focus {w} {a : Boat r τ n w}
    (ha : Good U g a) {c} (hc : ∀ i, (a i).Emits (c i))
    (hx : ∀ i, len C (x i) = 1) :
    Focus U (wordToll τ w) (fun i => w.grade (g i)) (fun i => r.key i w) c := by
  have hlen (v : Tree) (i) : len C (v.eval (x i)) = 1 := by
    induction v with
    | leaf => exact hx i
    | pair v w ih jh =>
      exact (len_tObj (v.eval _) (w.eval _)).trans (by rw [ih,jh,mul_one])
  refine ⟨fun i => (hc i).1,
     fun i x y j => ?_, fun i l x y j => ?_, fun {p} _ => ?_⟩
  · rw [(hc i).2.2.2.1]
    exact (Mor.push_le_iff ..).mp ((ha.1 i j).2.1 x y)
  · rw [(hc i).2.2.2.2]
    exact (Mor.push_le_iff ..).mp ((ha.1 i j).2.2 l x y)
  · refine sharp (D:=fun i => ((c i).R p).deg) (hlen w) (fun t ht => ?_)
    filter_upwards [ha.2 p t ht] with i hi
    rw [Mosaic.Isotope.descended (a:=(a i).a.room) (a i).iso
      ((hc i).2.2.1 p) ((hc i).1.aerial.air p)]
    exact hi


theorem lit [Marina]
    (hw : W.Deep) (L : S.Laws) (hx : ∀ i, len C (x i) = 1)
    (h : Targeted W U r τ) : Lit U r τ := by
  obtain ⟨m,a,q,pay⟩ := h
  have : ∀ i, NeZero (m i) := fun i => ⟨(q i).1⟩
  obtain ⟨b,e,link⟩ := fleet hw (a : Boat r τ m .leaf) (fun i => (q i).2.1)
  choose c hc using fun w i => Marina.launch L (b w i)
  intro y g hk hd
  have good w : Good U g (b w) := by
    induction w with
    | pair w v ih jh => exact pair (link w v) ih jh
    | leaf =>
      rw [e]
      constructor
      · intro i j
        erw [hk,hd]
        exact ⟨(q i).2.2 _,(q i).2.2 _⟩
      · intro p t ht
        filter_upwards [pay p t ht] with i hi
        rw [← funext (hk i),← funext (hd i)] at hi
        exact hi
  exact ⟨c, fun w => focus (good w) (hc w) hx, fun w i => (hc w i).2.1,
    fun w v i => (link w v i).scene (hc w i) (hc v i) (hc _ i)⟩

theorem targetLaw [Marina] : TargetLaw where lit := lit

end Fleet

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

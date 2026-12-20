/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Anchor
public import OAI.NumberTheory.RankCircuits.MW.Palette.Shop
import OAI.NumberTheory.RankCircuits.MW.Rotor.Flight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Rotor Basin Assembly
open scoped Tally

namespace Tree

structure Fuel (c : ℝˢ) (F : S.V.Flag) : Prop where
  box : F.box c
  cheap : S.height F ≼ 1
  mild : P.Mild F

def cost (m : Finset ι) (F : S.V.Flag) :=
  S.height F + ∑ i ∈ m, R.charge (P.y i) * R.pulse (P.x i) false F

/-- Outgoing ink with choice of sign. -/
def out (i : ι) (ε : Bool) := if ε then P.y i else -P.y i

def pass (m : Finset ι) (ε : ι → Bool) :=
  ∏ i ∈ m, C.lamp (P.x i) (out P i (ε i))

theorem out_mark (i b) : R.Mark (out P i b) := by
  unfold out; split; exact P.mark_seed _; exact (P.mark_seed _).neg

theorem works (m ε) : C.Works (pass P m ε) := by
  unfold pass
  induction m using Finset.induction_on with
  | empty => simpa using C.works_one
  | @insert i m u h => rw [Finset.prod_insert u]; exact ((out_mark P i _).works _).mul h

/-- Possible placements of the seed after handling m. -/
def lands (m : Finset ι) (F G : S.V.Flag) (ε : ι → Bool) :=
  Fog R G (carry S (pass P m ε) F)

def floor (c : ℝˢ) (m : Finset ι) (F : S.V.Flag) (k : C.G.R) :=
  ∀ G ε, Fuel P c G → lands P m F G ε → k ≤ₐ[2] S.height G

variable {P} {c : ℝˢ} {m : Finset ι} {F : S.V.Flag}

variable {i : ι} {k : C.G.R} {G Y : S.V.Flag}

theorem lands.prefix {s ε} (l : lands P m G Y ε)
    (f : Fog R G (carry S (C.lamp (P.x i) (out P i s)) F)) (e : i ∉ m) :
    lands P (insert i m) F Y (Function.update ε i s) := by
  have p : pass P m (Function.update ε i s) = pass P m ε :=
    Finset.prod_congr rfl fun j h => by rw [Function.update_of_ne (ne_of_mem_of_not_mem h e)]
  rw [lands,carry,pass,Finset.prod_insert e,Function.update_self,←pass,p,mul_comm,
    play_mul S.live (works ..) ((out_mark P i s).works _),Iso.move_mul]
  exact Fog.trans l (f.move _)

theorem floor.step {s} (h : floor P c (insert i m) F k) (e : i ∉ m)
    (f : Fog R G (carry S (C.lamp (P.x i) (out P i s)) F)) :
    floor P c m G k :=
  fun _ _ b l => h _ _ b (l.prefix f e)

theorem Fuel.ready (h : Fuel P c F) (i : ι) : R.Ready (P.x i) F where
  height := by trop -triggers only [h.cheap]
  pulse b := by trop -triggers only [h.mild i b]

theorem y_price (P : Palette R ι) (i : ι) : HasSt (R.charge (P.y i)) P.ρ := by
  simpa [mass,unit,Pi.single_apply] using
    (show HasSt (R.charge (P.y i)) (P.ρ * mass (unit i)) by
      simpa only [P.ink_unit] using P.charge (Admits.unit i))

variable {A N : S.V.Flag}

theorem twin (d : R.Deal (P.x i) c (P.y i) F A N) (h : Fuel P c F) :
    Fuel P c A ∧ Fuel P c N := by
  have p (j b) : R.pulse (P.x j) b A ≼ 1 ∧ R.pulse (P.x j) b N ≼ 1 := by
    trop -triggers only [observer_pulse (R:=R) d.leak (P.x j) b,h.mild j b,
      R.pulse_nn (P.x j) b A,R.pulse_nn (P.x j) b N]
  have q : S.height A ≼ 1 ∧ S.height N ≼ 1 := by
    trop -triggers only [d.main,h.cheap,h.mild i false,S.height_nn A,S.height_nn N,
      (y_price P i).bdd]
  exact ⟨⟨d.plus.box,q.1,fun j b => (p j b).1⟩,⟨d.minus.box,q.2,fun j b => (p j b).2⟩⟩

theorem budget (d : R.Deal (P.x i) c (P.y i) F A N) (e : i ∉ m) :
    cost P m A + cost P m N ≤ₐ[2] 2 * cost P (insert i m) F := by
  unfold cost; rw [Finset.sum_insert e,add_add_add_comm,←add_assoc (S.height F),mul_add 2 (_ + _)]
  refine (through d.main).add (.of_le ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [←mul_add,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (observer_pulse d.leak _ _) (P.mark_seed j).le.1

theorem run (cap : R.Cap c) (f : Fuel P c F) (low : floor P c m F k) :
    ∃ Y, Fuel P c Y ∧ lands P m F Y (fun _ => true) ∧
      S.height Y - k ≤ₐ[2] 2 ^ m.card * (cost P m F - k) ∧
      ∀ g, P.Watch g → Y.leak g Y ≤ 2 ^ m.card * F.leak g F := by
  induction m using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨F,f,?_,?_,by simp⟩
    · rw [lands,pass,Finset.prod_empty,carry,play_one S.live,Iso.move_one]
      exact .refl
    · simp only [cost,Finset.sum_empty,add_zero,Finset.card_empty,pow_zero,one_mul]
      exact .refl _
  | @insert i m e ih =>
    obtain ⟨A,N,d⟩ := R.brokers _ cap (P.mark_seed i) f.box (f.ready i)
    have a := low.step (s:=true) e (G:=A) d.plus.near
    have n := low.step (s:=false) e (G:=N) d.minus.near
    obtain ⟨Y,b,l,c₁,v⟩ := ih (twin d f).1 a
    obtain ⟨Z,t,r,c₂,_⟩ := ih (twin d f).2 n
    rw [Finset.card_insert_of_notMem e,pow_succ]
    refine ⟨Y,b,?_,?_,?_⟩
    · simpa using l.prefix (s:=true) (F:=F) d.plus.near e
    · have cc := (budget d e).mul_left_nonneg
        (show (0:C.G.R) ≤ 2 ^ m.card by positivity) (((HasSt.ofNat 2).pow m.card).bdd)
      trop +ring -triggers only [cc,c₁,c₂,n Z _ t r]
    · intro g w
      rw [mul_assoc]
      refine (v g w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith only [d.leak g (w i), N.leak_nonneg g N]

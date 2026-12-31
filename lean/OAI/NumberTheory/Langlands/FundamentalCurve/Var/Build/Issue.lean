module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Blank


/-!
# Issuing boards
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

open Filter

omit [Serre.Available] in
private lemma spend (hx : x.Neutral) (k : x.space.Cut) (g : x.space.Clear k) :
    ∃ A : R.N, ∃ f : Mor x.space.gen (R.nGen A),
      f.Epic ∧ x.space.Integral (R.ofN A) f ∧ f.ker = k := by
  obtain ⟨S,h⟩ := (R.exists_sub_nGen_iff hx.space.inN k).mpr g
  refine ⟨_, R.nGen.map S.proj, R.exact_nGen.map_epic S.proj_epic, ⟨S.proj,rfl⟩, ?_⟩
  rw [← R.exact_nGen.sub_eq_ker_proj, h]

def cellSlat (D : Deck t) {w : ℝ} (hw : 0 < w) : Slat D (D.cell w) :=
  ⟨1, fun _ ↦ .root D hw⟩

inductive Single {D : Deck t} (w : ℝ) : {x : Ctx R.Bundle} → Slat D x → Prop
  | cell (hw : 0 < w) : Single w (cellSlat D hw)

omit [Serre.Available] in
private lemma issue_tick {D : Deck t} (h : D.Clear) (a : Layout)
    (ha : 0 < a.count) (hw : 0 < a.w) (hb : a.bonus = 1) :
    ∃ A : R.N, ∃ m : Mount A, ∃ s : Unit → Slat D m.src,
      Fits s (fun _ ↦ a) ∧ m.pay.ker = bill s (fun _ ↦ a.all) ∧
      (a.count = 1 → Single a.w (s ())) := by
  obtain ⟨_ | n,w,b,ticket⟩ := a
  · exact (Nat.lt_irrefl _ ha).elim
  change b = 1 at hb
  subst b
  let a : Layout := ⟨n+1,w,1,ticket⟩
  let p := Blank.create h hw n
  let s := fun _ : Unit ↦ p.slat
  obtain ⟨A,f,ep,int,k⟩ := spend p.neutral _
    (clear_bill h s p.neutral (fun _ ↦ a.all))
  refine ⟨A, ⟨p.src,p.neutral,f,ep,int⟩, s, p.fits _, k, ?_⟩
  intro e
  have : n = 0 := Nat.succ.inj e
  subst n
  exact .cell hw

/-- Issue an exact blank board, provided payouts on full tickets stay bounded. -/
lemma issue (hd : ∀ i, (d i).Clear) (a : I → Layout)
    (ha : ∀ i, 0 < (a i).count) (hw : ∀ i, 0 < (a i).w) (hb : ∀ i, (a i).bonus = 1)
    (bd : ∃ C, ∀ᶠ i in U.f, (a i).out (d i) (a i).all ≤ C) :
    ∃ X : World R U, ∃ p : Board d Unit X,
      p.Good (fun i _ ↦ a i) ∧
      ∀ i, (a i).count = 1 → Single (a i).w (p.row i ()) := by
  choose A m s hf hk hs using fun i ↦ issue_tick (hd i) (a i) (ha i) (hw i) (hb i)
  have b : ∃ C, ∀ᶠ i in U.f, len R.N (A i) ≤ C := by
    obtain ⟨C,b⟩ := bd
    refine ⟨C, ?_⟩
    filter_upwards [b] with i l
    change len R.G (R.nGen (A i)) ≤ _
    rw [← codim_epic (m i).ep, hk, (hf i).codim_bill]
    simpa using l
  exact ⟨(plan R U).obj A b, ⟨⟨m⟩, s⟩, ⟨hf,hk⟩, hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

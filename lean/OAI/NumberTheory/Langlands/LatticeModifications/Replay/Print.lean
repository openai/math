module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Tests
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.EndRank
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Both
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RouteSquare
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Move
import OAI.NumberTheory.Langlands.Price.Rank

/-! # Printable films from the pair of sweeps -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {R : Route} {s : Show R} {C : ℝ}

private lemma portable_of {L n e} (sh : Shelf R 1 n e L) (hn : 1 ≤ n) (se : Small e) :
    portable R L := by
  have aux (P : Price (R.X 1).Act) (X) (h : P.Icc (-(wid e)) (wid e) X) :
      P.Icc (-1/32) (1/32) X :=
    ⟨fun _ p => h.1 (by unfold wid; linarith [se.2]), P.low_mono h.2
      (by unfold wid; linarith [se.2])⟩
  exact ⟨sh.carry, fun X x => ⟨aux _ _ (sh.phase 0 (Nat.zero_le _) X x),
    aux _ _ (sh.phase 1 hn X x)⟩⟩

private lemma test {D D' : TriCat.{0}} {S : D ⥤ D'} {T : Tags S} {m}
    (h : T.signs m) : Tests T m := by
  obtain ⟨a, e⟩ := h
  refine Or.inr ⟨fun j => !(a j), fun X => ?_⟩
  rw [e]
  exact Finset.sum_congr rfl (fun j _ => by by_cases u : a j = true <;> simp [u])

private lemma fixed {p q r : Prop} {f : ℕ → Prop}
    (h : ∃ᶠ t in atTop, p ∧ q ∧ r ∧ f t) :
    p ∧ q ∧ r ∧ ∃ᶠ t in atTop, f t :=
  let ⟨_,a,b,c,_⟩ := h.exists
  ⟨a,b,c,h.mono fun _ v => v.2.2.2⟩

lemma printing (sig : Signals s) (p : Program s C) (re : Detect.Signal.Reseed)
    {ε : ℝ} (sm : Small ε) :
    ∃ δ, 0 < δ ∧ ∀ (E : R.LastEdge) (tags : ℕ → Tags E.S),
      Runs R 0 E C δ → (∀ᶠ t in atTop, Released s 0 (tags t) δ t) →
        Small δ ∧ Prints s E tags (1/2/C/C) ε := by
  have law := p.law (0+1) (by unfold dawn turn; omega)
  obtain ⟨e,se,f⟩ := fits_planned (i := 0) p.large sm law
  obtain ⟨w,pos,h⟩ := positive sig p re e se
  obtain ⟨δ,dp,cost⟩ := f w pos
  refine ⟨δ,dp,?_⟩
  intro E tags run rel
  obtain ⟨H,fit⟩ := cost E run
  have d : δ ≤ 1/65536 := by linarith [fit.cost,sm.2,se.1]
  refine ⟨⟨dp,d⟩,H,fit.work,?_⟩
  intro η ep
  obtain ⟨μ,mp,le,cross⟩ := run.cross law (by linarith only [d]) se ep
  have one : 1 ≤ turn R.G := by unfold turn; omega
  obtain ⟨B,L,freq⟩ := h μ mp
  refine ⟨L,B.1,B.2, fixed ((freq.and_eventually rel).mono ?_)⟩
  rintro t ⟨⟨X,x,hx,D,u,rad,vault⟩,rel_t⟩
  obtain ⟨M,v,en,comp⟩ := vault trivial
  obtain ⟨Z, a, tri, low, old⟩ := rad.bound
  obtain ⟨sh,W,l,F,⟨_,b,wt⟩,fl⟩ := old rfl
  obtain ⟨sh₁,sh₂,U,lu,V,lv,_,_,⟨p,c,t₁⟩,⟨a₂,_,t₂⟩,mist,mg⟩ := en.vault
  refine ⟨portable_of sh le_rfl se, portable_of sh₁ one se, portable_of sh₂ one se, ?_⟩
  obtain ⟨y, hy, signs⟩ := hx.send le_rfl (se.2.trans (by norm_num))
    dp.le fit.cost run.exactS run.glove rel_t
  obtain ⟨A,q,aq,_,mass,_,_,att,last⟩ := fit.attach rad.budget
  let z := E.L.map q ≫ E.β.app D
  obtain ⟨J,_,fib⟩ := (R.X 0).Act.fiber z
  obtain ⟨K,κ,bound⟩ := (R.X 0).Act.fiber (z ≫ E.S.map a)
  obtain ⟨_,h,ht,_,eq⟩ := fib.coct (run.exactS tri) bound
  have pure : (R.X 1).Q.Icc 0 0 A := by simpa using aq
  let g : Prism R (E.L.obj A) := ⟨_,y,K,κ,h⟩
  refine ⟨⟨A,pure⟩,g,?_, mass, W,l,U,lu,V,lv, ?_, ?_⟩
  · refine ⟨?_, hy, ⟨_,_,bound, run.glove.low low ?_⟩,
      ⟨J,_,ht, shortFee (fib.susp att) last⟩⟩
    · have s₀ := run.seed 0 le_rfl
      exact ⟨fun _ p => s₀.ge pure.1 (by linarith only [p]),
        (R.Q 0).low_mono (s₀.low pure.2) (by norm_num)⟩
    · unfold wid; push_cast; linarith only [se.2,d]
  · intro Q
    have e : E.L.map (q ≫ R.γ.map (a ≫ b)) ≫ E.β.app W =
        (z ≫ E.S.map a) ≫ E.S.map b := by
      dsimp [z]
      erw [E.L.map_comp, Category.assoc, E.β.naturality (a ≫ b), E.S.map_comp]
      simp
    refine ⟨q ≫ R.γ.map (a ≫ b), ?_⟩
    rw [e]
    constructor
    · change κ ≫ _ = 0
      rw [←Category.assoc, bound.comp, Limits.zero_comp]
    · rw [Q.rk_comp_mono (run.boundaryRank se d wt fl)]
      exact Q.rk_add _ bound
  · intro Q
    refine ⟨a₂ ≫ p, _, E.S.map v, E.S.map c, ?_, run.entryRank se d en.mono, ?_, ?_⟩
    · rw [E.S.map_comp, Category.assoc, (run.exactS t₁).comp, Limits.comp_zero]
    · exact (run.presentRank se d t₁ t₂ mist).trans (add_le_add le_rfl le)
    intro j ok
    obtain ⟨a,m,o,testm,sign⟩ := signs j ok
    obtain ⟨_,_,_,sq,tiny⟩ := comp a o
    have veil : Veil R 0 _ _ c :=
      ⟨(sh₁.phase _ le_rfl _ lu).1, _, p, t₁, _,_,t₂.ext, (sh₂.phase _ le_rfl _ lv).1, mg⟩
    obtain ⟨_,_,_,l,sq',tiny',cell,_⟩ := cross one sq tiny veil m le_rfl aq q
    refine ⟨l,m,test testm,Remainder.rk_bound Q tiny' ?_ _⟩
    change (h ≫ y.p.sign j ≫ _) ≫ _ = (κ ≫ _) ≫ _
    rw [sign,Category.assoc,Category.assoc (E.S.map _ ≫ _), ←sq', ←Category.assoc, ←eq]
    simpa only [Category.assoc, z] using congrArg (κ ≫ ·) cell

end OAI.NumberTheory.Langlands.LatticeModifications.Replay

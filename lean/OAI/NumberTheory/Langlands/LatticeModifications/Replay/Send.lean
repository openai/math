module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack.PackPrice

/-! # Transferring a signal -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {J K : Type}

private def Choir.pair (p : Choir J) (q : Choir K) : Choir (J × K) where
  ok a := ∃ b c, p.ok b ∧ q.ok c ∧ a = fun i => b i.1 ^^ c i.2
  const b := ⟨_, _, p.const b, q.const false, by simp⟩
  add := by
    rintro _ _ ⟨b,c,h,l,rfl⟩ ⟨b',c',h',l',rfl⟩
    refine ⟨_, _, p.add h h', q.add l l', ?_⟩
    funext i
    dsimp
    cases b i.1 <;> cases c i.2 <;> cases b' i.1 <;> cases c' i.2 <;> rfl
  sep h := by
    apply Prod.ext
    · exact p.sep fun b t => by simpa using h _ ⟨_, _, t, q.const false, rfl⟩
    · exact q.sep fun c t => by simpa using h _ ⟨_, _, p.const false, t, rfl⟩

open Limits Preadditive

variable {C D : TriCat.{0}} {S : C ⥤ D}

section
variable [Fintype J] [Fintype K] {X : C}

private def Pack.expand (p : Pack X J) (q : ∀ j, Pack (p.obj j) K) : Pack X (J × K) where
  obj i := (q i.1).obj i.2
  incl i := (q i.1).incl i.2 ≫ p.incl i.1
  proj i := p.proj i.1 ≫ (q i.1).proj i.2
  same i := by rw [Category.assoc, ← Category.assoc (p.incl _), p.same, Category.id_comp,
    Pack.same]
  diff := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ n
    dsimp
    rw [Category.assoc, ← Category.assoc (p.incl _)]
    by_cases e : j = j'
    · subst j'
      rw [p.same, Category.id_comp]
      exact (q j).diff (fun h => n (Prod.ext rfl h))
    · rw [p.diff e, zero_comp, comp_zero]
  total := by
    rw [Fintype.sum_prod_type, ← p.total]
    apply Finset.sum_congr rfl
    intro j _
    symm
    calc
      _ = p.proj j ≫ (∑ k, (q j).proj k ≫ (q j).incl k) ≫ p.incl j := by
          rw [Pack.total, Category.id_comp]
      _ = _ := by simp [sum_comp, comp_sum]

lemma Pack.sign_incl (p : Pack X J) (a : J → Bool) (j : J) :
    p.incl j ≫ p.sign a = if a j then -(p.incl j) else p.incl j := by
  rw [Pack.sign, comp_sum, Finset.sum_eq_single j]
  · split <;> simp only [comp_neg, ← Category.assoc, p.same, Category.id_comp]
  · intro k _ n
    split <;> simp only [comp_neg, ← Category.assoc, p.diff n.symm, zero_comp, neg_zero]
  · simp

end

@[expose] def Tags.signs (T : Tags S) (m : S ⟶ S) : Prop :=
  ∃ a : T.Tag → Bool, ∀ X, m.app X = ∑ j,
    if a j then -(T.tap j).app X else (T.tap j).app X

private def Tags.mask (T : Tags S) (a : T.Tag → Bool) : S ⟶ S where
  app X := ∑ j, if a j then -(T.tap j).app X else (T.tap j).app X
  naturality X Y f := by
    rw [comp_sum, sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp

private lemma sign_pair [Fintype J] {X : C} (p : Pack X J) (T : Tags S)
    (q : ∀ j, Pack (S.obj (p.obj j)) T.Tag) (ex : TriCat.Exact S)
    (e : ∀ j k, (q j).proj k ≫ (q j).incl k = (T.tap k).app (p.obj j))
    (a : J → Bool) (b : T.Tag → Bool) :
    ((p.map ex).expand q).sign (fun i => a i.1 ^^ b i.2) =
    S.map (p.sign a) ≫ (T.mask b).app X := by
  have := ex.additive
  apply ((p.map ex).expand q).ext_out
  rintro ⟨j,k⟩
  rw [Pack.sign_incl]
  dsimp [Pack.expand, Pack.map]
  rw [Category.assoc, ←Category.assoc (S.map _), ← S.map_comp, p.sign_incl]
  have h : (T.mask b).app (p.obj j) = (q j).sign b := by simp only [Pack.sign, e, Tags.mask]
  cases a j <;>
    simp only [Bool.false_eq_true, ↓reduceIte, S.map_neg, neg_comp, comp_neg,
      NatTrans.naturality, h, ← Category.assoc, Pack.sign_incl] <;>
    cases b k <;> simp <;> rfl

variable {R : Route} {s : Show R} {t i : ℕ} {a b ε δ ε' : ℝ}

lemma Hot.send {X : (R.X (i+1)).Act} {x : Parcel R (i+1) X}
    (h : Hot s t a b ε x) (cap : a ≤ 4) (small : ε ≤ 1) (d : 0 ≤ δ) (cost : ε + 10*δ ≤ ε')
    {F : (R.X (i+1)).Act ⥤ (R.X i).Act} (ex : TriCat.Exact F)
    (g : Glove R.G (R.carry (i+1)) (R.carry i) F δ)
    {T : Tags F} (r : Released s i T δ t) :
    ∃ y : Parcel R i (F.obj X), Hot s t a b ε' y ∧
      ∀ c, y.signs.ok c → ∃ u m, x.signs.ok u ∧ T.signs m ∧
        y.p.sign c = F.map (x.p.sign u) ≫ m.app X := by
  choose q k e live val using fun j => r (x.p.obj j) _ (h.live j)
  let y : Parcel .. := ⟨_, (x.p.map ex).expand q, fun z => k z.1 z.2,
    x.signs.pair (.full _)⟩
  have ms : δ * (R.Q (i+1)).mass X ≤ δ*5 :=
    mul_le_mul_of_nonneg_left (by linarith [h.mass]) d
  have val' : score s t x - δ * (R.Q (i+1)).mass X ≤ score s t y := by
    rw [score, score, Fintype.sum_prod_type, x.p.mass, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => val j
  have v : (R.Q i).mass (F.obj X) ≤ (1+δ) * (R.Q (i+1)).mass X :=
    g.mass 0 (Nat.zero_le _) X
  refine ⟨y, ⟨fun j => live _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have u := g.phase 0 (Nat.zero_le _)
    exact ⟨fun _ l => u.ge h.phase.1 (by linarith),
      (R.Q i).low_mono (u.low h.phase.2) (by linarith)⟩
  · linarith [h.mass]
  · linarith [h.value]
  · linarith [h.deficit]
  · rintro _ ⟨c,b,hc,_,rfl⟩
    exact ⟨_, _, hc, ⟨b, fun _ => rfl⟩, sign_pair x.p T q ex e c b⟩

private def singleton (X : C) : Pack X Unit where
  obj _ := X
  incl _ := 𝟙 X
  proj _ := 𝟙 X
  same _ := Category.id_comp _
  diff h := (h (Subsingleton.elim ..)).elim
  total := by simp

lemma Signals.hot (sig : Signals s) (pos : 0 < ε) :
    ∀ᶠ t in atTop, ∃ X, ∃ x : Parcel R (dawn R.G) X, Hot s t 1 (1/2) ε x := by
  filter_upwards [sig.start ε pos] with t ht
  obtain ⟨g,X,l,ph,h,v,r⟩ := ht
  let x : Parcel .. := ⟨_, singleton X, fun _ => g, .full _⟩
  have e : score s t x = s.read t _ g X := by simp [score, x, singleton]
  refine ⟨_, x, fun _ => l, ph, v.trans (by linarith), ?_, ?_⟩
  · rw [e]
    linarith
  · rwa [e]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay

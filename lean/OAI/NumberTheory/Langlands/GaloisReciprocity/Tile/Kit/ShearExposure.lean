module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Probe

/-!
# Shear exposure

At fixed low reading, the hidden coarse letter drives an approximate
physical translation along (1,B), up to errors cheap **even unconditionally**.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Kit

open Real ArithmeticGeometry.Langlands.Pack Digit
open scoped Pointwise

variable {Ω α : Type} {r c f : ℕ} (k : Kit r c f) (p : FinLaw Ω)

def Slide (n : ℕ) (X Y : Ω → Cell c f) (v : Ω → ℝ) : Prop :=
  Close k.R p (N (c+f)) n (fun x => Cell.val (X x) - Cell.val (Y x)) v

structure Glide (n : ℕ) (B : Fin r → ℝ) (X Y : Ω → Word r c f) (v : Ω → ℝ) : Prop where
  first : k.Slide p n (fun x => (X x).1) (fun x => (Y x).1) v
  second : ∀ i, k.Slide p n (fun x => (X x).2 i) (fun x => (Y x).2 i) (fun x => B i * v x)
  inHull : ∀ x, v x ∈ k.hull 2

def hidden (x : Word r c f) := k.L x.1.1

/-- Set the hidden displacement to zero, making a mock input from the reading. -/
def anchor (B : Fin r → ℝ) (y : Kept r c f) : Word r c f :=
  (lowPerm B).symm ((0,y.1),y.2)

variable [HAPI] {A B : Fin r → ℝ} {a : ℝ}

lemma glide (X : Ω → Word r c f) (hB : ∀ i, |B i| ≤ k.R.size 0) :
    k.Glide p 12 B X (fun x => anchor B (k.S.low B (X x))) (fun x => k.hidden (X x)) := by
  let Y x := anchor B (k.S.low B (X x))
  have same x : (k.S.low B (Y x)).2 = (k.S.low B (X x)).2 := by
    change (lowPerm B ((lowPerm B).symm _)).2 = _
    rw [Equiv.apply_symm_apply]
  have val x : Cell.val (Y x).1 = residue c (k.S.top (X x).1) := by
    change Cell.val ((0 : Digit c), k.S.top (X x).1) = _
    simp [Cell.val_def,residue]
  have h0 : Close k.R p (N (c+f)) 3
      (fun x => Cell.val (X x).1 - Cell.val (Y x).1) (fun x => k.hidden (X x)) := by
    apply (k.close_top p (fun x => (X x).1)).also
    intro x
    rw [val,hidden]
    ring
  refine ⟨h0.up (by decide), fun i => ?_, fun _ => k.point _⟩
  have h := (close_low k.R p k.S hB X i).symm.add (close_low k.R p k.S hB Y i)
  change k.Slide _ _ _ (fun x => (Y x).2 i) _
  refine (((h.add (h0.mul (hB i)))).also ?_).up (by decide)
  intro x
  rw [same]
  ring

section
variable {k p} {v : Ω → ℝ}

lemma Slide.add {X Y} (h : k.Slide p 12 X Y v) (Z : Ω → Cell c f) :
    k.Slide p 13 (X+Z) (Y+Z) v := by
  unfold Slide at h
  apply (((close_cell_add k.R p X Z).sub (close_cell_add k.R p Y Z)).add h).also
  intro x
  rw [Pi.add_apply,Pi.add_apply]
  ring

lemma Slide.sub {X Y} (h : k.Slide p 12 X Y v) (Z : Ω → Cell c f) :
    k.Slide p 13 (Z-X) (Z-Y) (-v) := by
  unfold Slide at h
  apply (((close_cell_sub k.R p Z X).sub (close_cell_sub k.R p Z Y)).sub h).also
  intro x
  rw [Pi.sub_apply,Pi.sub_apply,Pi.neg_apply]
  ring

lemma Glide.add {X Y} (h : k.Glide p 12 B X Y v) (Z : Ω → Word r c f) :
    k.Glide p 13 B (X+Z) (Y+Z) v :=
  ⟨h.first.add (fun x => (Z x).1), fun i => (h.second i).add (fun x => (Z x).2 i), h.inHull⟩

lemma Glide.sub {X Y} (h : k.Glide p 12 B X Y v) (Z : Ω → Word r c f) :
    k.Glide p 13 B (Z-X) (Z-Y) (-v) := by
  refine ⟨h.first.sub (fun x => (Z x).1), fun i => ?_, fun x => k.minus (h.inHull x)⟩
  simp only [Pi.neg_apply,mul_neg]
  exact (h.second i).sub (fun x => (Z x).2 i)

omit [HAPI] in
lemma Glide.in_diff {X Y n} (h : k.Glide p n B X Y v) :
    ∀ x, v x ∈ k.W.carrier - k.W.carrier := by
  rw [← k.two]
  exact h.inHull

lemma from_glide (hA : ∀ i, |A i| ≤ k.R.size 0)
    (ha : |A ⬝ᵥ B - a| ≤ exp (k.R.J - k.prec))
    {n} (hn : n ≤ 30) {X} (K : Ω → α) (F : α → Word r c f)
    (h : k.Glide p n B X (fun x => F (K x)) v) :
    k.Script p (fun x => k.S.high A (X x)) K a v := by
  refine k.motion p X K F v v hA (B := B) ?_ h.inHull (Close.up h.first hn)
    (fun i => Close.up (h.second i) hn)
  intro x
  rw [mul_comm,abs_mul]
  refine mul_le_mul ?_ ha (abs_nonneg _) (by norm_num)
  obtain ⟨t,ht,s,hs,e⟩ := h.in_diff x
  rw [← e]
  exact (abs_sub ..).trans (by simpa using (add_le_add (k.valid.bound _ ht)
    (k.valid.bound _ hs)).trans (show (1:ℝ)+1 ≤ 2 from by norm_num))
end

variable [HProd]

lemma entropy_hidden (B : Fin r → ℝ) :
    k.W.m ≤ (FinLaw.unif _).condEntropy k.hidden (k.S.low B) + k.R.cost 5 := by
  let q := FinLaw.unif (Word r c f)
  refine k.m_le.trans (conditional_lower (k.S.lowClear B) _ _ _ ?_)
  refine k.code q (k.close_top q Prod.fst) _ _ ?_ ?_
  · intro x y h

    simp only [hidden, Tile.low, Prod.mk.injEq] at h
    rw [h.1,h.2.1]
  · intro x y h e
    apply (k.S.lowClear B).injective
    rw [id_eq,id_eq,lowClear_apply,lowClear_apply]
    have h₁ := congrArg Prod.fst (cell_inj e)
    exact Prod.ext h₁ (Prod.mk.inj h).2

theorem shearTests (hA : ∀ i, |A i| ≤ k.R.size 0) (hB : ∀ i, |B i| ≤ k.R.size 0)
    (ha : |A ⬝ᵥ B - a| ≤ exp (k.R.J - k.prec)) {err} (he : k.R.cost 44 ≤ err) :
    ShearTests k.S k.W k.prec err A B a := by
  have g := k.glide (FinLaw.unif _) id hB
  have s := from_glide hA ha (by decide) (k.S.low B) (anchor B) g
  refine ⟨fun hs => s.predict g.in_diff hs he, ?_, s.thin 0 ?_ ?_⟩
  · intro extra hs neg
    have gx := k.glide (FinLaw.unif (Word r c f × Word r c f)) Prod.fst hB
    let K (x : Word r c f × Word r c f) := (k.S.low B x.1,x.2)
    cases neg
    · have g' := gx.add Prod.snd
      exact (from_glide hA ha (by decide) K (fun t => anchor B t.1 + t.2) g').predict
        g'.in_diff hs he
    · have g' := gx.sub Prod.snd
      exact (from_glide hA ha (by decide) K (fun t => t.2 - anchor B t.1) g').predict
        g'.in_diff hs he

  · intro C _ _ d hd
    refine (k.cheap _ (by decide) (fun x => k.plus (g.inHull _) (k.single (hd _)))).trans ?_
    change _ ≤ (FinLaw.unif _).condEntropy k.hidden (k.S.low B) + 0 + _
    linarith only [k.entropy_hidden B, k.R.cost_J 5, k.R.cost_add 5 5,
      k.R.cost_mono (by decide : max 5 5+1 ≤ 42)]
  · rw [add_zero]
    exact add_le_add le_rfl he

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Kit

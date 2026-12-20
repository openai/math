module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Load

/-! Support conditions for spectator matrices used in packing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

variable {S A B : Obj.{0}} {m : ℕˢ}

@[internal] def Fits (P : zMat S) (f g : S ⟶ᵢ B) : Prop :=
  ∀ i j, P i j ≠ 0 → f j = g i

lemma Fits.const (P : zMat S) (b : B) : Fits P (iconst S b) (iconst S b) :=
  fun _ _ _ => by simp only [iconst_apply]

lemma Fits.map {P : zMat S} {f g : S ⟶ᵢ B} (h : Fits P f g) (u : B ⟶ᵢ A) :
    Fits P (icomp u f) (icomp u g) := fun i j hp => by rw [icomp_apply,icomp_apply,h i j hp]

lemma Fits.inf {P : zMat A} {f g : A ⟶ᵢ B} (h : Fits P f g) (x : HP S A) :
    Fits (hpInf x P) (icomp f (hpGet x)) (icomp g (hpGet x)) := by
  standardize with h
  intro i j hp
  unfold Port.infM at hp
  rw [x.vary_of_fiber _ (x.fiber_of_vary_ne _ hp)] at hp
  exact h _ _ hp


lemma hpFree.const (x : HP S A) (b : B) : hpFree x (iconst S b) := by
  standardize; exact Port.free_const b

lemma hpFree.map {C : Obj.{0}} {x : HP S A} {f : S ⟶ᵢ B} (h : hpFree x f) (k : B ⟶ᵢ C) :
    hpFree x (icomp k f) := by standardize with h; exact h.map k

lemma hpOrth.get {x : HP S A} {y : HP S B} (h : hpOrth x y) :
    hpFree x (hpGet y) := by standardize with h; exact h.free

lemma hpOrth.node {x : HP S A} {y : HP S (HFin m)} (h : hpOrth x y) :
    hpFree x (hpNode y) := by standardize with h; exact h.free.map (fun i => (i : ℤ))

section
variable {x : HP S A} {P : zMat S} {f g : S ⟶ᵢ fixed ℤ}

lemma Fits.neg (h : Fits P f g) : Fits P (-f) (-g) :=
  fun i j hp => by rw [Arr.neg_apply,Arr.neg_apply,h i j hp]

lemma Fits.smul (a : ℤˢ) (h : Fits P f g) : Fits P (a • f) (a • g) :=
  fun i j hp => by rw [Arr.smul_apply,Arr.smul_apply,h i j hp]

lemma Fits.tick {f g : S ⟶ᵢ fixed ℝ} (h : Fits P f g) :
    Fits P (tickMany f) (tickMany g) :=
  fun i j hp => by rw [tickMany_apply,tickMany_apply,h i j hp]

lemma hpFree.neg (h : hpFree x f) : hpFree x (-f) := by
  standardize with h; exact h.map (-·)


lemma hpFree.zero (x : HP S A) : hpFree x (0 : S ⟶ᵢ fixed ℤ) := by
  standardize; exact Port.free_const (0:ℤ)

lemma hpFree.smul (a : ℤˢ) (h : hpFree x f) : hpFree x (a • f) := by
  standardize with h; exact h.map (a • ·)

lemma hpFree.add (hf : hpFree x f) (hg : hpFree x g) : hpFree x (f+g) := by
  standardize with hf hg; exact hf.map₂ hg (·+·)

lemma hpFree.tick {f : S ⟶ᵢ fixed ℝ} (hf : hpFree x f) :
    hpFree x (tickMany f) := by
  standardize with hf
  intro s a; dsimp only; rw [hf]

end

lemma hpFree.fits {x : HP S A} {f : S ⟶ᵢ B} (hf : hpFree x f) (M : S ⟶ᵢ zMat A) :
    Fits (hpVary x M) f f := by
  standardize with hf
  exact fun _ _ h => hf.fiber (x.fiber_of_vary_ne M h)

lemma hpFree.fits_inf {x : HP S A} {f : S ⟶ᵢ B} (hf : hpFree x f) (P : zMat A) :
    Fits (hpInf x P) f f := by
  standardize with hf
  exact fun _ _ h => hf.fiber (x.fiber_of_vary_ne _ h)

lemma hpFree.fits_shift {x : HP S (HFin m)} {f : S ⟶ᵢ B} (hf : hpFree x f)
    (z : S ⟶ᵢ fixed ℤ) : Fits (hpShift x z) f f := by
  standardize with hf
  exact fun _ _ h => hf.fiber (x.fiber_of_vary_ne _ h)


lemma hpOrth.shift_inf [HIdx S] [ha : HFinite A]
    {x : HP S (HFin m)} {y : HP S A} (h : hpOrth x y)
    (P : zMat A) {z w : S ⟶ᵢ fixed ℤ} (hzw : Fits (hpInf y P) z w) :
    hpInf y P * hpShift x z = hpShift x w * hpInf y P := by
  standardize with h ha hzw
  let := Fintype.ofFinite A
  apply h.symm.intertwine
  intro s a ha
  exact congrArg (shiftM m) (hzw _ _ (by simpa [Port.infM,y.vary_put] using ha))

lemma hpOrth.shift_shift [HIdx S] {m' : ℕˢ}
    {x : HP S (HFin m)} {y : HP S (HFin m')} (h : hpOrth x y)
    {z w : S ⟶ᵢ fixed ℤ} (hz : hpFree y z) (hw : hpFree x w) :
    hpShift x z * hpShift y w = hpShift y w * hpShift x z := by
  standardize with h hz hw
  exact h.vary_comm (hz.map (shiftM m)) (hw.map (shiftM m'))

end OAI.NumberTheory.RankCircuits.Pas

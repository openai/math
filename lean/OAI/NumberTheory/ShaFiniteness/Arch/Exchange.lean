module

public import OAI.NumberTheory.ShaFiniteness.Arch.Fresh
public import OAI.NumberTheory.ShaFiniteness.Op.Perm
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/-!
# Moving a fresh port
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

variable {A : NSA.Obj.{0}}

namespace Op

@[internal] def transposition (A : NSA.Obj.{0}) : HPerm (A ×ᵢ A) :=
  ★(Equiv.prodComm A A)

private lemma transposition_sq : transposition A * transposition A = 1 := by standardize; ext; all_goals rfl

private lemma transposition_inv : (transposition A)⁻¹ = transposition A := inv_eq_of_mul_eq_one_right transposition_sq

variable [HIdx A] {K G : Type} [Field K] [Group G]

private lemma transposition_move (f : Op A K G) :
    inflate hpFst f * perm (transposition A) = perm (transposition A) * inflate hpSnd f := by
  apply ext; intro i j g
  rw [coeff_mul_perm, coeff_perm_mul, transposition_inv, coeff_inflate, coeff_inflate]
  split_ifs with h k k
  · standardize; rfl
  · exfalso; standardize with h k
    exact k (Prod.ext (congrArg Prod.snd h) rfl)
  · exfalso; standardize with h k
    exact h (Prod.ext rfl (congrArg Prod.fst k))
  · rfl

variable {S : NSA.Obj.{0}} [HIdx S] {p q : HP S A}
    (ho : hpOrth p q)

def swap : Op S K G :=
  inflate (hpPair p q ho) (perm (transposition A))

omit [HIdx S] in
lemma swap_on : Jets.OnPort (hpPair p q ho) (swap ho : Op S K Gate) :=
  ⟨_,rfl⟩

lemma swap_mul (f : Op A K G) : inflate p f * swap ho = swap ho * inflate q f := by
  have := congrArg (inflate (hpPair p q ho)) (transposition_move f)
  rw [inflate_mul, inflate_mul, ← inflate_subport, hpPair_fst,
    ← inflate_subport, hpPair_snd] at this
  exact this

lemma swap_sq : swap ho * swap ho = (1 : Op S K G) := by
  rw [swap, ← inflate_mul, ← perm_mul, transposition_sq, perm_one, inflate_one]

lemma swap_unit : IsUnit (swap ho : Op S K G) :=
  isUnit_iff_exists.mpr ⟨_,swap_sq ho, swap_sq ho⟩

omit [HIdx S]
variable [Nonempty S]

@[simp] lemma pure_swap : (swap ho : Op S K G).Pure := by simp [swap]

variable [NumberField K] (n : ℕˢ)

@[simp] lemma good_swap : (swap ho : Op S K G).Good n := by simp [swap]

@[simp] lemma cost_swap : (swap ho : Op S K G).cost n = 0 := by simp [swap]

end Op

namespace Tape

variable {D : Script} {S : Square D} {t : Tape S} [t.Register]
  [HIdx A] {p q : HP D.S A} {X : t.Cut}

lemma auto_swap (t : Tape S) [t.Register] (I : Set ℕ) (ho : hpOrth p q) :
    t.Auto I (Op.swap ho) :=
  .of_pure (good_swap ..) (pure_swap ..) (swap_unit ..)

lemma Fresh.swap (h : t.Fresh q X) (ho : hpOrth p q) :
    t.Fresh p ((t.act (Op.swap ho)).map X) := by
  rintro _ hr hp ⟨f,rfl⟩
  have hg := (good_swap (K := D.K) (G := Gate) ho D.n).rat
  have hr' : (inflate q f).Rat D.n := by simpa using hr
  have hp' : (inflate q f).Pure := by simpa using hp
  rw [Stable, ← Hom.mul_map, ← t.act_mul hr hg, swap_mul,
    t.act_mul hg hr', Hom.mul_map]
  exact (t.act _).map_mono (h hr' hp' ⟨_,rfl⟩)

end Tape
end OAI.NumberTheory.ShaFiniteness

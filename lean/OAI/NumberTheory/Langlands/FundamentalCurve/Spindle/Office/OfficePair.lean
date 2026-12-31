module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stack
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Profiles on direct sums
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

namespace Office

structure Sound {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    (p : Office L) : Prop extends Live p where
  top : p.reg ⊤
  sup : ∀ {a b}, p.reg a → p.reg b → p.reg (a ⊔ b)
  inf : ∀ {a b}, p.reg a → p.reg b → p.reg (a ⊓ b)
  sup_mod : ∀ {a b}, p.reg a → p.reg b →
    p.d a + p.d b ≤ p.d (a ⊔ b) + p.d (a ⊓ b)

open bip

variable {C : Ac} [Abel C] {X Y : C}

structure Pair (p : Office (Sb X)) (q : Office (Sb Y)) (r : Office (Sb (bip X Y))) : Prop where
  reg : ∀ {A B}, r.reg (A.prod B) ↔ p.reg A ∧ q.reg B
  d : ∀ {A B}, p.reg A → q.reg B → r.d (A.prod B) = p.d A + q.d B

lemma peel (K : Sb (bip X Y)) :
    ∃ A B, K ⊔ ((⊥ : Sb X).prod ⊤) = Sb.prod A ⊤ ∧
      K ⊓ ((⊥ : Sb X).prod ⊤) = (⊥ : Sb X).prod B := by
  refine ⟨_,inr.pull K,(Sb.prod_interval (S := ⊥) (S' := ⊤) le_sup_right (by simp)).symm,?_⟩
  ext x
  simp only [Sb.mem_inf,Sb.mem_prod,Sb.mem_top,and_true,Sb.mem_bot,Mor.mem_pull]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [show inr.act (snd.act x) = x from el_ext (by simp [h]) (by simp)]

variable [Measured C]
variable {p : Office (Sb X)} {q : Office (Sb Y)} {r : Office (Sb (bip X Y))}

lemma Pair.call (h : Pair p q r) (a : p.Sound) (b : q.Sound) (c : r.Sound) (t) :
    r.call [] t = p.call [] t + q.call [] t := by
  have rkprod (A : Sb X) (B : Sb Y) : rk (A.prod B) = rk A + rk B := (len C).sb_prod ..
  apply le_antisymm
  · apply c.toLive.call_le
    intro K hk
    obtain ⟨A,B,u,v⟩ := peel K
    have i := h.reg.mpr ⟨a.bot,b.top⟩
    have x := c.sup hk i
    have y := c.inf hk i
    have z := c.sup_mod hk i
    have k := Ranked.rk_sup_add_rk_inf K ((⊥ : Sb X).prod ⊤)
    rw [u,h.reg] at x
    rw [v,h.reg] at y
    rw [u,v,h.d a.bot b.top,h.d x.1 x.2,h.d y.1 y.2] at z
    rw [u,v,rkprod,rkprod,rkprod] at k
    refine le_trans ?_ (add_le_add (a.toLive.le_call _ _ x.1) (b.toLive.le_call _ _ y.2))
    simp only [obj,CutTilt.bonus_nil]
    linarith only [z,congrArg (t * ·) k]
  rw [← le_sub_iff_add_le]
  refine a.toLive.call_le fun A x => ?_
  rw [le_sub_comm]
  refine b.toLive.call_le fun B y => ?_
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (c.toLive.le_call _ _ (h.reg.mpr ⟨x,y⟩))
  simp only [obj,CutTilt.bonus_nil,h.d x y,rkprod]
  exact le_of_eq (by ring)

end Office
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

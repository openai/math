module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glint

/-!
# Linearization of the tooth parameters

At a knot at depth one, write the tooth parameters to first order
in a suitable pair of coordinates, which we define here. Use finite
differences: take a step E in one column direction, normalize the
difference by the parameter for E. Then the result lies in the
local ring. And if we vary the starting point of this step by moving
along a line not containing E, the residue of the normalized
difference doesn't change: just specialize through the vertical
for that line (where the normalizing factor is a unit!). Hence the
residue is constant.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

namespace Page

def posX (A : Page q) : X :=
  (A.peg e₂ - beta q * A.peg e₁) / (alpha q - beta q)
def posY (A : Page q) : X := A.posX - A.peg e₁

lemma peg1 (A : Page q) : A.peg e₁ = A.posX - A.posY :=
  (sub_sub_cancel _ _).symm

lemma peg2 (A : Page q) : A.peg e₂ = alpha q * A.posX - beta q * A.posY := by
  rw [posY]
  have e : A.posX * (alpha q - beta q) = _ :=
    div_mul_cancel₀ _ (alpha_sub_beta q)
  linear_combination -e

abbrev Point.volt {A : Page q} (x : A.Point) (d : ℕ) : Span X :=
  knot x.R A.posX A.posY A.z d

variable [FiberAPI] {A : Page q} {x : A.Point}

namespace Point.Knot

lemma pos_gen (k : x.Knot) : x.m = x.R * (⌜A.posX⌝ + ⌜A.posY⌝ + ⌜A.z⌝) := by
  have m : A.posX ∈ x.m := by
    rw [posX]; silk [x.ring,hub x,k.all e₁,k.all e₂]
  have g := k.gen 1
  change x.m = x.R * (⌜A.rib 1⌝ + ⌜A.rib (1*_)⌝ + _) at g
  rw [one_mul,Page.rib,Page.rib,act_one,
    show act (GL2.turn : Kq q) e₁ = e₂ by rw [act_e₁]; rfl] at g
  silk [A.peg1,A.peg2,x.ring,hub x]

end Point.Knot

-- Silk hints.
lemma Point.volt_kit (x : A.Point) (d : ℕ) :
    Local x.R x.m ∧ Silk.Over x.R (x.volt d) ∧
    A.posX ∈ x.volt d ∧ A.posY ∈ x.volt d ∧
    A.peg e₁ ∈ x.volt d ∧ A.peg e₂ ∈ x.volt d := by
  unfold volt knot
  silk [A.peg1,A.peg2,x.ring,hub x]

lemma peg_read (e : A.n = 1) {S T : Vec q}
    (fst : Rotor.read q S.1 = Rotor.read q T.1)
    (snd : Rotor.read q S.2 = Rotor.read q T.2) :
    A.peg S = A.peg T := by
  rw [← sub_eq_zero,← (whirl (1 : Reel q)).w.eq_zero,peg_diff_w,(v q).eq_zero,e]
  have x := (read_zero q _).mp (show Rotor.read q (S.1-T.1) = 0 from by rw [map_sub,fst,sub_self])
  have y := (read_zero q _).mp (show Rotor.read q (S.2-T.2) = 0 from by rw [map_sub,snd,sub_self])
  simp only [dew_eq,OneMemClass.coe_one,inv_one,act_one,Prod.fst_sub,Prod.snd_sub,x,y]
  simp

namespace Point.Knot

variable (k : x.Knot)
include k

private lemma parallel (E T S : Vec q) (g : Reel q)
    (u : E ∉ line A.n g.1) (h : T - S ∈ line A.n g.1) :
    (A.peg (T+E) - A.peg T) - (A.peg (S+E) - A.peg S) ∈ x.m * ⌜A.peg E⌝ := by
  have m (V) : A.peg (V+E) - A.peg V ∈ x.R * ⌜A.peg E⌝ := by
    have e := k.clear.peg_sub (V+E) V
    rw [add_sub_cancel_left] at e
    silk [x.ring]
  obtain ⟨c,mc,e⟩ := mem_mul_atom.mp (sub_mem (m T) (m S))
  refine mem_mul_atom.mpr ⟨c,x.small_mem (k.on (whirl g)) mc ?_,e⟩
  rw [sub_sub_sub_comm] at e
  have lt := (A.peg_small ..).mpr h
  have s : (whirl g).w (A.peg (T+E) - A.peg (S+E)) < 1 := by
    rw [peg_diff_w,add_sub_add_right_eq_sub,← peg_w]
    exact lt
  rw [peg_w,← A.peg_diff_w] at lt
  mist only [congrArg (whirl g).w e,A.peg_one (g := g) u,s,lt]

variable (e : A.n = 1) (d : ℕ)
include e

lemma step {E : Vec q} (side : E = e₁ ∨ E = e₂) (T : Vec q) :
    A.peg (T+E) - A.peg T - A.peg E ∈ x.m * x.volt d := by
  have u : E ∉ line A.n (Reel.lower 1).val := by
    rcases side with rfl|rfl <;>
      (simp only [mem_line,e,← read_zero]; simp [Reel.lower,act,e₁,e₂,GL2.inv_c,GL2.inv_d])
  obtain ⟨z,g,p,l⟩ : ∃ (z : ℤ_[q]) (g : Reel q), E ∉ line A.n g.1 ∧
      T - (z,z) ∈ line A.n g.1 := by
    rcases side with rfl|rfl
    · exact ⟨T.1,Reel.turn,by
        simp only [mem_line,e,← read_zero]
        simp [Reel.turn,act,e₁,GL2.inv_c,GL2.inv_d]⟩
    exact ⟨T.2,1,by simp only [mem_line,e,← read_zero]; simp [e₂]⟩
  have a := parallel k E T _ g p l
  have b := parallel k E (z,z) 0 (Reel.lower 1) u
    (by simp [mem_line,Reel.lower,act,GL2.inv_c,GL2.inv_d])
  rw [zero_add,peg_zero,sub_zero] at b
  have i : A.peg E ∈ x.volt d := by
    rcases side with rfl|rfl <;> silk [x.volt_kit d]
  silk

private lemma steps {E : Vec q} (side : E = e₁ ∨ E = e₂) (T : Vec q) (i : ℕ) :
    A.peg (T + i • E) - A.peg T - i * A.peg E ∈ x.m * x.volt d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    convert add_mem ih (step k e d side (T + i • E)) using 1
    ring

/-- The linearization rule. -/
lemma linear (T : Vec q) {u v : X}
    (gu : Glint A u (Rotor.needle q T)) (gv : Glint A v (Rotor.needle q T ^ q.val)) :
    A.peg T - (u * A.posX - v * A.posY) ∈ x.m * x.volt d := by
  have rep (w : ℤ_[q]) : ∃ i : ℕ, Rotor.read q w = i := by
    use (PadicInt.toZMod w).val
    rw [read_eq,← map_natCast (algebraMap (ZMod q.val) (kL q)),ZMod.natCast_zmod_val]
  obtain ⟨i,ei⟩ := rep T.1
  obtain ⟨j,ej⟩ := rep T.2
  have p : A.peg T - (i * A.peg e₁ + j * A.peg e₂) ∈ x.m * x.volt d := by
    rw [peg_read e (T := i • e₁ + j • e₂)
      (by simp [e₁,e₂,ei,nsmul_eq_mul]) (by simp [e₁,e₂,ej,nsmul_eq_mul])]
    have a := steps k e d (Or.inl rfl) 0 i
    rw [zero_add,peg_zero,sub_zero] at a
    convert add_mem a (steps k e d (Or.inr rfl) (i • e₁) j) using 1
    ring
  rw [Rotor.needle,ei,ej] at gu
  rw [needle_pow,ei,ej] at gv
  have m := gu.equal ((Glint.nat A i).add ((Glint.nat A j).mul (alpha_glint A))) x
  have n := gv.equal ((Glint.nat A i).add ((Glint.nat A j).mul (beta_glint A))) x
  rw [A.peg1,A.peg2] at p
  have s : (u - (i+j*alpha q)) * A.posX - (v - (i+j*beta q)) * A.posY ∈ x.m * x.volt d := by
    silk [x.volt_kit d]
  convert sub_mem p s using 1
  ring

lemma linear_rib (i : ℕ) :
    A.rib (rotor q ^ i) - (alpha q ^ i * A.posX - beta q ^ i * A.posY) ∈
      x.m * x.volt d :=
  k.linear e d _ (by rw [needle_col]; exact (alpha_glint A).pow i)
    (by rw [needle_col,pow_right_comm]; exact (beta_glint A).pow i)

end Point.Knot
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber

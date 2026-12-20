module
public import OAI.NumberTheory.RankCircuits.EC.Rational
public import OAI.NumberTheory.RankCircuits.EC.Euclidean
public import OAI.NumberTheory.RankCircuits.EC.Tune

/-!
# Preparing seeds

Take integral multiples until bar is a period and the points lie
in the kernel of reduction at all preassigned small primes. Then
adjust the theta gauge for each generator and each pair sum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Steps

/-- A system of lifts. -/
structure Shoots (r : ℕ) where
  lift : Steps r →+ Z

def Shoots.point {r} (S : Shoots r) := pr.comp S.lift

lemma Shoots.pr_lift {r} (S : Shoots r) (x) : pr (S.lift x) = S.point x := rfl

namespace Model

structure Prepared (E : Model) {r} (S : Shoots r) (bad : Finset Nat.Primes) : Prop where
  inj : Function.Injective S.point
  rat : ∀ x, E.Rational (S.point x)
  flat : ∀ x, pr (bar (S.lift x)) = 0
  small : ∀ p ∈ bad, ∀ e : ℂ ≃+* Cp p, ∀ x, E.rho (.fin e) (S.point x) < 1

variable {r : ℕ}

lemma prepare {E : Model} {a : Steps r →+ Pt} (ha : Function.Injective a)
    (rat : ∀ x, E.Rational (a x)) (bad : Finset Nat.Primes) :
    ∃ S : Shoots r, E.Prepared S bad := by
  let z i := (a (step i)).up
  choose b bp bf using fun i => bar_tors (z i)
  choose d dp ds using fun (i : Fin r × bad) => (rat (step i.1)).disk i.2
  let n := (∏ i, b i) * ∏ j, d j
  have pos : 0 < n := mul_pos (Finset.prod_pos fun i _ => bp i) (Finset.prod_pos fun j _ => dp j)
  let S : Shoots r := ⟨combine (fun i => n • z i)⟩
  have step' (i) : S.lift (step i) = n • z i := combine_step _ _
  have point (x) : S.point x = a (n • x) := by
    induction x using Steps.induction with
    | basis i => rw [← S.pr_lift,step',map_nsmul,map_nsmul,pr_up]
    | zero => simp
    | add _ _ hx hy => rw [map_add,hx,hy,smul_add,map_add]
    | neg _ hx => rw [map_neg,hx,smul_neg,map_neg]
  refine ⟨S,?_,?_,?_,?_⟩
  · intro x y h
    rw [point,point] at h
    exact nsmul_right_injective pos.ne' (ha h)
  · intro x; rw [point]; exact rat _
  · intro x
    induction x using Steps.induction with
    | basis i =>
      obtain ⟨m,hm⟩ : b i ∣ n :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      rw [step',map_nsmul, hm, mul_comm,mul_smul,map_nsmul,bf,smul_zero]
    | zero => simp
    | add _ _ hx hy => simp [hx,hy]
    | neg _ hx => simp [hx]
  · intro p hp e x
    induction x using Steps.induction with
    | basis i =>
      let j : Fin r × bad := (i,⟨p,hp⟩)
      obtain ⟨m,hm⟩ : d j ∣ n :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      rw [point,map_nsmul,hm,mul_comm,mul_smul]
      exact (E.rho_nsmul_le ..).trans_lt (ds j e)
    | zero => simp
    | add _ _ hx hy => rw [map_add]; exact (E.rho_ultra ..).trans_lt (max_lt hx hy)
    | neg _ hx => simpa

inductive Key : Steps r → Prop
  | one (i) : Key (step i)
  | pair (i j) (ne : i ≠ j) : Key (step i + step j)

lemma Key.ne {x : Steps r} (h : Key x) : x ≠ 0 := by
  intro he
  cases h with
  | one i => simpa using congrFun he i
  | pair i j ne => simpa [step,Pi.single_apply,ne,Ne.symm ne] using congrFun he i

lemma set_keys {a : Steps r →+ Pt} (ha : Function.Injective a)
    (f : Steps r → ℂ) (hf : ∀ x, Key x → f x ≠ 0) :
    ∃ B : Bichar Pt ℂ, ∀ x, Key x → B (a x) (a x) = f x := by
  let y x := Complex.log (f x)
  let M i j := if i = j then y (step i) else
    (y (step i + step j) - y (step i) - y (step j))/2
  choose l hl using fun i => extends_hom ha (combine (M i))
  choose k hk using fun i =>
    extends_hom ha (combine (fun j => if i = j then (1:ℂ) else 0))
  let A P Q := ∑ i, k i P * l i Q
  have lft P Q R : A (P+Q) R = A P R + A Q R := by
    simp [A,add_mul,Finset.sum_add_distrib]
  have rgt P Q R : A P (Q+R) = A P Q + A P R := by
    simp [A,mul_add,Finset.sum_add_distrib]
  have m i j : A (a (step i)) (a (step j)) = M i j := by simp [A,hk,hl]
  refine ⟨{
    toFun := fun P Q => Complex.exp (A P Q)
    nz := fun _ _ => Complex.exp_ne_zero _
    left := fun _ _ _ => by rw [lft,Complex.exp_add]
    right := fun _ _ _ => by rw [rgt,Complex.exp_add] }, ?_⟩
  intro x hx
  suffices A (a x) (a x) = y x from
    (congrArg Complex.exp this).trans (Complex.exp_log (hf x hx))
  cases hx with
  | one i => simp [m,M]
  | pair i j ne =>
    simp [lft,rgt,m,M,ne,Ne.symm ne,add_comm (step j) (step i)]
    ring

def multiply (B D : Bichar Pt ℂ) : Bichar Pt ℂ where
  toFun P Q := B P Q * D P Q
  nz := by simp
  left _ _ _ := by rw [B.add_left,D.add_left,mul_mul_mul_comm]
  right _ _ _ := by rw [B.add_right,D.add_right,mul_mul_mul_comm]

def adjust (E : Model) (B : Bichar Pt ℂ) : Model :=
  { E with T := { E.T with gauge := multiply E.T.gauge B } }

lemma sigma_adjust (E : Model) (B : Bichar Pt ℂ) (z) :
    (E.adjust B).T.sigma z = E.T.sigma z * B (pr z) (pr z) := by
  have q : (E.adjust B).T.q z z = E.T.q z z * B (pr z) (pr z) := (mul_assoc ..).symm
  rw [Theta.sigma,q,← mul_assoc]; rfl

variable {E : Model} {S : Shoots r} {bad : Finset Nat.Primes}

lemma Prepared.point_ne (H : E.Prepared S bad) {x} (hx : Key x) :
    pr (S.lift x) ≠ 0 := (map_ne_zero_iff _ H.inj).mpr hx.ne

structure Primed (E : Model) (S : Shoots r) (bad : Finset Nat.Primes) : Prop
    extends E.Prepared S bad where
  fixed : ∀ x, Key x → ∀ g : Aut.G, g (E.T.sigma (S.lift x)) = E.T.sigma (S.lift x)
  norm : ∀ x, Key x → ∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p,
    (World.fin e).v (E.T.sigma (S.lift x)) = E.rho (.fin e) (S.point x)

lemma Prepared.prime (H : E.Prepared S bad) :
    ∃ F : Model, F.a = E.a ∧ F.b = E.b ∧ F.Primed S bad := by
  choose! d dn df dv using
    fun x (hx : Key x) => (H.rat x).denominator (H.point_ne hx)
  have ne (x) (hx : Key x) : E.T.sigma (S.lift x) ≠ 0 :=
    mt (E.T.sigma_eq_zero _).mp (H.point_ne hx)
  obtain ⟨B,hB⟩ := set_keys H.inj (fun x => d x / E.T.sigma (S.lift x))
    (fun x hx => div_ne_zero (dn x hx) (ne x hx))
  have eq (x) (hx : Key x) : (E.adjust B).T.sigma (S.lift x) = d x := by
    rw [sigma_adjust,S.pr_lift,hB _ hx,mul_div_cancel₀ _ (ne x hx)]
  refine ⟨E.adjust B,rfl,rfl,⟨H.inj,H.rat,H.flat,H.small⟩,?_,?_⟩
  · intro x hx g; rw [eq x hx]; exact df x hx g
  · intro x hx p e; rw [eq x hx]; exact dv x hx p e

end Model
end OAI.NumberTheory.RankCircuits.EC

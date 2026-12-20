module

public import OAI.NumberTheory.ShaFiniteness.Flags.Rare.Bridge
public import OAI.NumberTheory.ShaFiniteness.Flags.Rare.Marker

/-!
# Amplification and special rare bit pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Rare

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] {m : Meter X}

lemma amplify (ht : m.Tensor) {A B : Type*} {z : TapeBits → A} (hz : Balanced z)
    (f g : A → B) (hf : Balanced (fun w => f (z w))) (hg : Balanced (fun w => g (z w)))
    (n : ℕ) :
    ∃ v : TapeBits → Fin n → A, Balanced v ∧
      Balanced (fun w i => f (v w i)) ∧ Balanced (fun w i => g (v w i)) ∧
      dist (m.read (fun w i => f (v w i))) (m.read (fun w i => g (v w i))) ^ 2 =
        n * dist (m.read (fun w => f (z w))) (m.read (fun w => g (z w))) ^ 2 := by
  induction n with
  | zero =>
      refine ⟨fun _ => Fin.elim0, balanced_subsingleton _, balanced_subsingleton _,
        balanced_subsingleton _, ?_⟩
      simp [m.read_subsingleton]
  | succ n ih =>
      obtain ⟨v,hv,hfv,hgv,e⟩ := ih
      let a : ℕ ↪ ℕ := ⟨(2*·), by intro i j eq; dsimp at eq; omega⟩
      let b : ℕ ↪ ℕ := ⟨(2*·+1), by intro i j eq; dsimp at eq; omega⟩
      have d : Disjoint (a '' Set.univ) (b '' Set.univ) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
        change 2*j+1=2*i at eq
        omega
      have ez := (dependsOn_univ z).rename a
      have ev := (dependsOn_univ v).rename b
      let p w : Fin (n+1) → A := Fin.cons (z (w ∘ a)) (v (w ∘ b))
      let k := Fin.consEquiv (fun _ : Fin (n+1) => B)
      have ek (u : A → B) :
          (fun w i => u (p w i)) =
          (fun w => k (u (z (w ∘ a)), fun i => u (v (w ∘ b) i))) := by
        funext w i
        cases i using Fin.cases <;> simp [p,k]
      refine ⟨p, ((hz.rename a).prod (hv.rename b) ez ev d).equiv
        (Fin.consEquiv (fun _ => A)), ?_⟩
      have fa := ez.map f
      have ga := ez.map g
      have fb := ev.map (fun t i => f (t i))
      have gb := ev.map (fun t i => g (t i))
      have fp := (hf.rename a).prod (hfv.rename b) fa fb d
      have gp := (hg.rename a).prod (hgv.rename b) ga gb d
      rw [ek, ek g]
      refine ⟨fp.equiv k, gp.equiv k, ?_⟩
      rw [m.read_equiv fp, m.read_equiv gp, m.read_prod fp, m.read_prod gp,
        ht.dist_sq d (m.ch_read fp.fst fa) (m.ch_read gp.fst ga)
          (m.ch_read fp.snd fb) (m.ch_read gp.snd gb),
        m.dist_read_rename hf hg, m.dist_read_rename hfv hgv, e, Nat.cast_succ]
      ring

private def flip (d : Bool) : Equiv.Perm Bool where
  toFun x := x ^^ d
  invFun x := x ^^ d
  left_inv x := by cases x <;> cases d <;> decide
  right_inv x := by cases x <;> cases d <;> decide

variable {n : ℕ}

private def xor (d : Fin n → Bool) : Equiv.Perm (Fin n → Bool) :=
  Equiv.piCongrRight (fun i => flip (d i))

private lemma row {A : Type*} {r : TapeBits → A} {x y : TapeBits → Fin n → Bool}
    (m : Meter X) (hn : 0 < n)
    (hx : Balanced (fun w => (x w, r w))) (hy : Balanced (fun w => (y w, r w)))
    (g : A → Fin n → Bool)
    (h : ∀ w, y w = x w ∨ y w = xor (g (r w)) (x w)) :
    dist (m.read (fun w => (x w, r w))) (m.read (fun w => (y w, r w))) ≤
      2 * √(rate X) := by
  classical
  let d a := if g a = fun _ => false then fun _ => true else g a
  have hd (a) : d a ≠ fun _ => false := by
    unfold d
    split
    · intro e
      simpa using congrFun e ⟨0, hn⟩
    · assumption
  refine dist_involution m hx hy (fun t => (xor (d t.2) t.1, t.2)) ?_ ?_ ?_
  · rintro ⟨v,a⟩
    exact Prod.ext ((xor (d a)).symm_apply_apply v) rfl
  · rintro ⟨v,a⟩ e
    refine hd a (funext fun i => ?_)
    have l : v i = (v i ^^ d a i) := congrFun (congrArg Prod.fst e) i
    cases hv : v i <;> simpa [hv] using l.symm
  · intro w
    rcases h w with e|e
    · left; simp [e]
    by_cases k : g (r w) = fun _ => false
    · left
      rw [e, k]
      exact Prod.ext (funext fun i => Bool.xor_false _) rfl
    · right; simpa [d,k]

variable {A : Type*}

private lemma block [Finite A] (m : Meter X)
    (a : A) (hn : 0 < n) (hn' : 2 * n ≤ Nat.card A)
    {x y : TapeBits → Fin n → Bool} (rc : TapeBits → (Fin n → A) × (Fin n → A))
    (hx : Balanced (fun w => (x w, rc w)))
    (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd : ∀ z i, D z i = true → z.1 i = a ∧ z.2 i = a)
    (e : ∀ w, y w = xor (D (rc w)) (x w)) :
    dist (m.read x) (m.read y) ≤ 4 * √(rate X) := by
  obtain ⟨p,g,hg⟩ := packing a hn' D hd
  let r w := (p (rc w)).1
  let c w := (p (rc w)).2
  have bx : Balanced (fun w => (x w,r w,c w)) :=
    hx.equiv (Equiv.prodCongr (Equiv.refl _) p)
  let k := Equiv.prodCongrLeft (fun z => xor (D (p.symm z)))
  have ek (w) : (y w,r w,c w) = k (x w,r w,c w) := by
    refine Prod.ext ?_ rfl
    change y w = xor (D (p.symm (p (rc w)))) (x w)
    rw [p.symm_apply_apply,e]
  have fy : Balanced (fun w => (y w,r w,c w)) := (funext ek).symm ▸ bx.equiv k
  have eq (w) : y w = x w ∨
      (y w = xor (g (r w)) (x w) ∧ y w = xor (g (c w)) (x w)) := by
    rw [e]
    by_cases h : D (rc w) = fun _ => false
    · left
      rw [h]
      exact funext fun _ => Bool.xor_false _
    · right
      simp [r,c,(hg _ h).1,(hg _ h).2]
  rw [show (4:ℝ) = 2 + 2 by norm_num, add_mul]
  refine (dist_payload m bx k ek).trans (add_le_add ?_ ?_)
  · exact row m hn (bx.equiv (Equiv.prodAssoc ..).symm).fst
      (fy.equiv (Equiv.prodAssoc ..).symm).fst g fun w => (eq w).imp_right And.left
  · let swap := Equiv.prodCongr (Equiv.refl (Fin n → Bool))
      (Equiv.prodComm (Fin n → A) (Fin n → A))
    exact row m hn ((bx.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst
      ((fy.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst g
      fun w => (eq w).imp_right And.right

lemma square_pair (ht : m.Tensor) (k : ℕ) (hn : 0 < n) (hn' : 2 * n ≤ 2 ^ k) :
    ∃ x y : TapeBits → Bool, Balanced x ∧ Balanced y ∧
      prob (fun w => x w ≠ y w) = ((2^k)^2)⁻¹ ∧
      n * dist (m.read x) (m.read y) ^ 2 ≤ (4 * √(rate X)) ^ 2 := by
  let A := Fin (2 ^ k)
  let a : A := ⟨0, pow_pos (by decide) _⟩
  have ca : Nat.card A = 2 ^ k := Nat.card_fin _
  have card : Nat.card (Bool × A × A) = 2 ^ (1 + (k + k)) := by
    rw [Nat.card_prod, Nat.card_prod, ca, pow_add, pow_add, pow_one,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  obtain ⟨z,-⟩ := Reg.exists_disjoint card ∅
  let d (t : A × A) := decide (t = (a,a))
  let g (t : Bool × A × A) := flip (d t.2) t.1
  have hy : Balanced (fun w => g (z w)) :=
    (z.balanced.equiv (Equiv.prodCongrLeft fun t => flip (d t))).fst
  refine ⟨_,_,z.balanced.fst,hy,?_,?_⟩
  · have e (t : Bool × A × A) : t.1 ≠ g t ↔ t.2 = (a,a) := by
      rcases t with ⟨b,t⟩
      by_cases h : t = (a,a) <;> cases b <;> simp [g,d,h,flip]
    rw [prob_congr (fun w => e (z w)), z.balanced.snd.prob_eq, Nat.card_prod, ca]
    simp [sq]
  obtain ⟨v,hv,-,-,e⟩ := amplify ht z.balanced Prod.fst g z.balanced.fst hy n
  rw [← e]
  let rc (w) := (fun i => (v w i).2.1, fun i => (v w i).2.2)
  refine pow_le_pow_left₀ dist_nonneg (block m a hn (ca.symm ▸ hn') rc ?_
    (fun t i => d (t.1 i,t.2 i)) ?_ (fun _ => rfl)) _
  · exact (hv.equiv (Equiv.arrowProdEquivProdArrow ..)).equiv
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow ..))
  · simp [d]

end OAI.NumberTheory.ShaFiniteness.Rare

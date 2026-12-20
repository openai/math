module
public import OAI.NumberTheory.RankCircuits.Leaf.RV

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher
open Leaf

variable {P A B I : Type}

def Cover (x : P → A) := ∃ Q : Type, Finite Q ∧ Nonempty Q ∧
    ∃ e : P ≃ A × Q, ∀ p, x p = (e p).1

namespace Cover

theorem equiv (e : P ≃ A) : Cover (e : P → A) :=
  ⟨Unit,inferInstance,inferInstance,e.trans (Equiv.prodPUnit _).symm,fun _ => rfl⟩

theorem bijective {x : P → A} (h : Function.Bijective x) : Cover x :=
  equiv (Equiv.ofBijective x h)

theorem fst [Finite B] [Nonempty B] : Cover (@Prod.fst A B) :=
  ⟨B,inferInstance,inferInstance,Equiv.refl _,fun _ => rfl⟩

theorem comp {x : P → A} {y : A → B} (h : Cover x) (k : Cover y) :
    Cover (fun p => y (x p)) := by
  obtain ⟨Q,_,_,e,s⟩ := h
  obtain ⟨R,_,_,d,t⟩ := k
  exact ⟨R × Q,inferInstance,inferInstance,
    (e.trans (d.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc ..),
    fun p => by dsimp only; rw [s,t]; rfl⟩


theorem pi [Finite I] {x : P → A} (h : Cover x) :
    Cover (fun f : I → P => fun i => x (f i)) := by
  obtain ⟨Q,_,_,e,s⟩ := h
  exact ⟨I → Q,inferInstance,inferInstance,
    (Equiv.piCongrRight (fun _ => e)).trans (Equiv.arrowProdEquivProdArrow ..),
    fun f => funext fun i => s _⟩

theorem uniform [Finite P] [Nonempty P] [Finite A] [Nonempty A]
    {x : P → A} (h : Cover x) : Uniform x := by
  obtain ⟨Q,_,_,e,s⟩ := h
  rw [funext s]
  exact (Uniform.equiv e).comp Uniform.fst

theorem exists_perm [Finite A] [Nonempty A] {x y : P → A}
    (h : Cover x) (k : Cover y) :
    ∃ w : Equiv.Perm P, ∀ p, x (w p) = y p := by
  obtain ⟨Q,_,_,e,s⟩ := h
  obtain ⟨R,_,_,d,t⟩ := k
  have z := Nat.card_congr (d.symm.trans e)
  rw [Nat.card_prod,Nat.card_prod] at z
  obtain ⟨g⟩ := Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos z)
  refine ⟨(d.trans ((Equiv.refl _).prodCongr g)).trans e.symm,fun p => ?_⟩
  rw [s,t,Equiv.trans_apply,e.apply_symm_apply]
  rfl

theorem exists_of_dvd [Finite P] [Nonempty P] [Finite A]
    (h : Nat.card A ∣ Nat.card P) : ∃ x : P → A, Cover x := by
  obtain ⟨n,h⟩ := h
  have : NeZero n := ⟨by rintro rfl; rw [Nat.mul_zero] at h; exact Nat.card_pos.ne' h⟩
  obtain ⟨e⟩ := Finite.card_eq.mp
    (show Nat.card P = Nat.card (A × Fin n) by rw [h,Nat.card_prod,Nat.card_fin])
  exact ⟨_,(equiv e).comp fst⟩

theorem of_transitive [Finite P] [Nonempty P] {x : P → A}
    (h : ∀ a b, ∃ t : Equiv.Perm P, ∀ p, x p = a ↔ x (t p) = b) :
    Cover x := by
  let p := Classical.arbitrary P
  choose f hf using fun a => h a (x p)
  exact ⟨{q // x q = x p},inferInstance,⟨⟨p,rfl⟩⟩,
    ((Equiv.sigmaFiberEquiv x).symm.trans (Equiv.sigmaCongrRight
      (fun a => (f a).subtypeEquiv (hf a)))).trans (Equiv.sigmaEquivProd A {q // x q = x p}),
    fun _ => rfl⟩

theorem surj_add [Finite P] [AddGroup P] [AddGroup A] (f : P →+ A)
    (h : Function.Surjective f) : Cover (f : P → A) := by
  refine of_transitive (fun a b => ?_)
  obtain ⟨k,t⟩ := h (b-a)
  refine ⟨Equiv.addLeft k,fun p => ?_⟩
  change _ ↔ f (k+p) = b
  rw [map_add,t,sub_eq_add_neg,add_assoc,
    add_eq_left,neg_add_eq_zero]
  exact eq_comm

end Cover
end Cipher
end OAI.NumberTheory.RankCircuits

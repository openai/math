module
public import OAI.NumberTheory.ShaFiniteness.Initial.SendHt

/-!
# Branch rendering
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

variable (u : Setup)

@[internal] def br (σ : u.d.Br) : u.params.k.Gal := ★(σ)

theorem br_inj : Function.Injective u.br := by
  intro σ τ h
  by_contra e
  standardize with h
  exact e h

theorem br_surj : Function.Surjective u.br := by
  intro σ
  let x : Hy u.d.Br := ★(σ)
  obtain ⟨τ,e⟩ := standard_of_mem Set.finite_univ (x := x) (by standardize; trivial)
  refine ⟨τ, ?_⟩
  dsimp [x] at e; standardize with e; exact e.symm

private theorem exists_partial (A : u.d.Bop) (s : Finset u.d.Br) :
    ∃ M : u.params.branch, ∀ σ ∈ s, M (u.br σ) = u.send (A σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert σ s h ih =>
    obtain ⟨M,m⟩ := ih
    refine ⟨★[a := u.send (A σ)](Function.update M σ a), ?_⟩
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ
    · standardize; simp
    · rw [←m τ hτ]
      standardize; exact Function.update_of_ne (ne_of_mem_of_not_mem hτ h) _ _

theorem exists_sendB (A : u.d.Bop) :
    ∃ M : u.params.branch, ∀ σ, M (u.br σ) = u.send (A σ) := by
  let := Fintype.ofFinite u.d.Br
  simpa using u.exists_partial A Finset.univ

def sendB (A : u.d.Bop) : u.params.branch := (u.exists_sendB A).choose

@[simp] theorem sendB_apply (A : u.d.Bop) (σ) :
    u.sendB A (u.br σ) = u.send (A σ) := (u.exists_sendB A).choose_spec σ

theorem br_ext {M N : u.params.branch} (h : ∀ σ, M (u.br σ) = N (u.br σ)) : M = N := by
  have k : ∀ σ, M σ = N σ := by
    intro σ; obtain ⟨τ,rfl⟩ := u.br_surj σ; exact h τ
  standardize with k; exact funext k

theorem sendB_lift (A : u.d.R) : u.sendB (u.d.lift A) = u.params.vert (u.send A) :=
  u.br_ext (fun _ => by simp)

@[simp] theorem sendB_zero : u.sendB 0 = 0 := by
  apply u.br_ext; intro σ; simp; standardize; rfl

@[simp] theorem sendB_one : u.sendB 1 = 1 := by
  apply u.br_ext; intro σ; simp; standardize; rfl

theorem sendB_add (A B : u.d.Bop) : u.sendB (A+B) = u.sendB A + u.sendB B := by
  apply u.br_ext; intro σ
  rw [sendB_apply, Pi.add_apply, send_add, ←u.sendB_apply, ←u.sendB_apply]
  standardize; rfl

theorem sendB_neg (A : u.d.Bop) : u.sendB (-A) = -u.sendB A := by
  apply u.br_ext; intro σ
  rw [sendB_apply, Pi.neg_apply, send_neg, ←u.sendB_apply]
  standardize; rfl

theorem sendB_mul {A B : u.d.Bop}
    (h : ∀ σ, (A σ).FiniteSupport) (k : ∀ σ, (B σ).FiniteSupport) :
    u.sendB (A*B) = u.sendB A * u.sendB B := by
  apply u.br_ext; intro σ
  rw [sendB_apply, Pi.mul_apply, u.send_mul (h σ) (k σ), ←u.sendB_apply, ←u.sendB_apply]
  standardize; rfl

theorem sendB_ok {A : u.d.Bop} (h : ∀ σ, (A σ).Integral) :
    u.params.OkB (u.sendB A) := by
  intro σ
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  rw [sendB_apply]
  exact u.send_ok (h τ)

theorem sendB_ht {A : u.d.Bop} (h : A.Good) {c : ℝ} (k : A.Costs c) :
    u.params.htB (u.sendB A) ≤ₐ[2] std c := by
  obtain ⟨σ,e⟩ : ∃ σ, u.params.htB (u.sendB A) = u.params.ht (u.sendB A σ) := by
    standardize
    exact exists_eq_ciSup_of_finite.imp fun σ r => congrArg (· / _) r.symm
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  rw [e, u.sendB_apply]
  exact (u.send_ht (h τ)).trans (((HasSt.of_std _).le (HasSt.of_std _)).mp (k τ))

theorem sendB_price {A : u.d.Bop} (h : A.Rat) :
    u.params.priceB (u.sendB A) ≼ 1 := by
  let := Fintype.ofFinite u.d.Br
  obtain ⟨x,hx,g,k⟩ := Op.rat_common (s := Finset.univ) (fun σ _ => h σ)
  obtain ⟨b,hb⟩ := (Set.finite_range fun σ => (Op.scalar x * A σ).cost u.d.n).bddAbove
  obtain ⟨c,hc⟩ := exists_gt (max b ((Op.scalar x : u.d.R).cost u.d.n))
  rw [max_lt_iff] at hc
  have clear : ∀ σ, u.Clears x (u.sendB A σ) c := by
    intro σ
    obtain ⟨τ,rfl⟩ := u.br_surj σ
    rw [u.sendB_apply]
    exact u.send_clear (h τ).supp hx g (k τ (Finset.mem_univ _)) hc.2
      ((hb (Set.mem_range_self τ)).trans_lt hc.1)
  have le : u.params.priceB (u.sendB A) ≤ std c := by
    unfold Params.priceB
    rw [div_le_iff₀ (Op.cast_pos (OAI.NumberTheory.ShaFiniteness.Fits.large u.d.S))]
    standardize with clear
    exact commonPrice_le clear
  trop [u.params.priceB_nonneg (u.sendB A)]

theorem sendB_cheap {A : u.d.Bop} (h : A.Rat) : u.params.CheapB (u.sendB A) := by
  trop [u.sendB_price h]

theorem send_cheap {A : u.d.R} (h : A.Rat u.d.n) : u.params.Cheap (u.send A) := by
  rw [←u.params.cheapB_vert, ←u.sendB_lift]
  exact u.sendB_cheap (fun _ => h)

end OAI.NumberTheory.ShaFiniteness.Init.Setup

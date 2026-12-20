module

public import OAI.NumberTheory.RankCircuits.Aero.Post

/-! # Label portfolios -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K α β γ : Type} [Field K] {P : Market S K}

/-- An asset whose signals are functions of a label. -/
abbrev Ledger (P : Market S K) (α : Type) := Asset P (α → K)

def along (f : β → α) : (α → K) →ₐ[K] (β → K) :=
  AlgHom.pi fun b => Pi.evalAlgHom _ _ (f b)

/-- Pullback along label map. -/
def pre (f : β → α) : Ledger P α →+o Ledger P β :=
  issue (along f)

@[simp] lemma pre_mint (f : β → α) (D) :
    pre f (mint P D) = mint P (D.map (fun g => g ∘ f)) :=
  issue_mint ..

@[simp] lemma pre_post (f : β → α) {X} (L : Layout S X) (g) :
    pre f (post P L g) = post P L (fun x b => g x (f b)) :=
  issue_post ..

@[simp] lemma pre_coin (f : β → α) (c) :
    pre (P := P) f (coin c) = coin c := issue_coin ..

@[simp] lemma pre_id (x : Ledger P α) : pre id x = x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [pre_mint]
  rfl

@[gcongr] lemma pre_le_pre (f : β → α) {x y : Ledger P α} (h : x ≤ y) :
    pre f x ≤ pre f y := (pre f).monotone' h

lemma pre_pre (f : β → α) (g : γ → β) (x : Ledger P α) :
    pre g (pre f x) = pre (f ∘ g) x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  simp only [pre_mint]; rfl


def combine {X Y I : Type*} [Fintype I] [AddZeroClass X] [Preorder X]
    [AddCommMonoid Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    (f : I → X →+o Y) : X →+o Y where
  toFun x := ∑ i, f i x
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]
  monotone' := fun _ _ h => Finset.sum_le_sum fun i _ => (f i).monotone' h

/-- Replicate at independent labels. -/
def repeatBy (I : Type) [Fintype I] : Ledger P α →+o Ledger P (I → α) :=
  combine fun i => pre (· i)

lemma repeatBy_apply (I : Type) [Fintype I] (x : Ledger P α) :
    repeatBy I x = ∑ i, pre (· i) x := rfl

lemma repeatBy_mint (I : Type) [Fintype I] (D : Device S (α → K)) :
    repeatBy I (mint P D) =
      mint P (Device.pi (fun i => D.map fun f x => f (x i))) := by
  simp [repeatBy_apply,Function.comp_def]

def readAll (α : Type) [Finite α] : (α → K) →ₗ[K] K where
  toFun f := ∑ᶠ a, f a
  map_add' f g := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
  map_smul' c f := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma readAll_sum [Fintype α] (f : α → K) : readAll α f = ∑ a, f a :=
  finsum_eq_sum_of_fintype _

/-- Cost: sum label coefficients to form the tensor. -/
def cost [Finite α] : Ledger P α →o EReal :=
  charge (readAll α)


lemma cost_mint [Finite α] (D : Device S (α → K)) :
    cost (mint P D) = P.worth (D.map (readAll α)) :=
  charge_mint ..

lemma cost_mint' [Fintype α] (D : Device S (α → K)) :
    cost (mint P D) = P.worth (D.map fun f => ∑ a, f a) := by
  rw [cost_mint,show ⇑(readAll (K:=K) α) = _ from funext readAll_sum]

lemma cost_post [Fintype α] {X} [Finite X] (L : Layout S X) (f : X → α → K) :
    cost (post P L f) = embedBot (P.q.val L (fun x => ∑ a, f x a)) := by
  rw [post,cost_mint']
  exact P.base ..

lemma cost_ext [Finite α] {x y : Ledger P α}
    (h : ∀ r, cost (r + x) ≤ cost (r + y)) : x ≤ y := by
  let := Fintype.ofFinite α
  refine asset_le fun R => ?_
  let D : Device S (α → K) := R.map fun l a => l (Pi.single a 1)
  have e (z : Ledger P α) : cost (mint P D + z) = run R z := by
    obtain ⟨E,rfl⟩ := mint_surj P z
    rw [← mint_prod,cost_mint',run_mint]
    refine P.iso (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
    intro p
    change ∑ a, R.val _ (Pi.single a 1) * E.val _ a = R.val p.1 (E.val p.2)
    have hx : ∑ a, E.val p.2 a • (Pi.single a 1 : α → K) = E.val p.2 := by
      ext
      simp [Finset.sum_apply,Pi.single_apply]
    symm
    nth_rw 1 [← hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [← e,← e]
  exact h _


variable [Finite α] [Finite β]

@[gcongr] lemma cost_mono {x y : Ledger P α} (h : x ≤ y) : cost x ≤ cost y := cost.monotone h

@[simp] lemma cost_coin (x : Ledger P α) (c) : cost (x + coin c) = cost x + c := charge_coin ..

@[simp] lemma cost_equiv (x : Ledger P α) (e : β ≃ α) :
    cost (pre e x) = cost x := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [pre_mint,cost_mint',cost_mint']
  exact P.iso (.refl _) (fun _ _ _ h => h) (fun i => e.sum_comp (D.val i)) (fun _ => rfl)


lemma cost_prod (x : Ledger P α) (y : Ledger P β) :
    cost (pre Prod.fst x + pre Prod.snd y) = cost x + cost y := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨D,rfl⟩ := mint_surj P x
  obtain ⟨E,rfl⟩ := mint_surj P y
  rw [pre_mint,pre_mint,← mint_prod,cost_mint',cost_mint',cost_mint',← P.prod]
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (by simp [Fintype.sum_prod_type, Finset.sum_mul_sum]) (fun _ => rfl)


lemma Market.worth_pure (P : Market S K) : P.worth (Device.pure 1) = 0 := by
  change P.worth (baseDev _ _) = _
  rw [P.base,P.q.val_one,map_zero]

private def sell (P : Market S K) : Asset P K →+ EReal where
  toFun := charge LinearMap.id
  map_zero' := by rw [← mint_zero,charge_mint]; exact P.worth_pure
  map_add' x y := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    rw [← mint_prod,charge_mint,charge_mint,charge_mint]
    exact P.prod D E

lemma Market.worth_pi (P : Market S K) {I : Type} [Fintype I] (D : I → Device S K) :
    P.worth (Device.pi D) = ∑ i, P.worth (D i) := by
  have e X : P.worth X = sell P (mint P X) := (charge_mint (P:=P) LinearMap.id X).symm
  simp [e]

lemma cost_repeatBy (I : Type) [Fintype I] (x : Ledger P α) :
    cost (repeatBy I x) = Fintype.card I • cost x := by
  let := Fintype.ofFinite α
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [repeatBy_mint,cost_mint',cost_mint',← Finset.card_univ,← Finset.sum_const,← P.worth_pi]
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (by simp [Finset.prod_apply,Fintype.prod_sum]) (fun _ => rfl)

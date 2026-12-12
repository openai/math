module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet
import Mathlib.GroupTheory.Perm.ViaEmbedding
import all OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.LoopCost

-- Private: reuse Lookup's file-private proof via same-cycle reflections.

/-!
# Algebra for a thermal displacement estimate

Spelling out the permutation identity in
`Schanuel.DigitPhase.LoopCost` in a form that works with
stabilizations even of odd dimensions (through agreement modulo
small support, see sequel). Application here purely to thermal
metric geometry. The expression lets us estimate displacements.

Adapted from Rainbow.Lookup including its reflection trick for
general permutations; credits apply as there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Toll

open Equiv

section

variable {G : Type*} [Group G]

/-- The table rotation. -/
def surround (R S V : G) : G := R⁻¹ * (S * V * S⁻¹) * R

/-- A squared product using the same rotation twice. -/
def ripple (R S V B : G) : G :=
  (surround R S V * B) * (surround R S V * B)

lemma ripple_le (δ : G → ℝ)
    (plus : ∀ g h, δ (g * h) ≤ δ g + δ h)
    (inv : ∀ g, δ g⁻¹ = δ g)
    (R S V B : G) (hR : δ R = 0) (hV : δ V = 0) (hB : δ B = 0) :
    δ (ripple R S V B) ≤ 4 * δ S := by
  have h : δ (surround R S V * B) ≤ 2 * δ S := by
    unfold surround
    linarith [plus S V, plus (S * V) S⁻¹, plus R⁻¹ (S * V * S⁻¹),
      plus (R⁻¹ * (S * V * S⁻¹)) R, plus (R⁻¹ * (S * V * S⁻¹) * R) B, inv S, inv R]
  exact (plus ..).trans (by linarith)

end

section

variable {X Y : Type} {e : X → Y} {p q : Perm X} {p' q' : Perm Y}

/-- A pointwise compatibility used on agreement regions. -/
def Agrees (e : X → Y) (p : Perm X) (p' : Perm Y) : Prop :=
  ∀ x, e (p x) = p' (e x)

lemma Agrees.mul (h : Agrees e p p') (k : Agrees e q q') :
    Agrees e (p * q) (p' * q') :=
  fun x => (h (q x)).trans (congrArg p' (k x))

lemma Agrees.inv (h : Agrees e p p') :
    Agrees e p⁻¹ p'⁻¹ := by
  intro x
  apply p'.injective
  rw [← h]
  simp

lemma Agrees.ripple {r s v b : Perm X} {r' s' v' b' : Perm Y}
    (hr : Agrees e r r') (hs : Agrees e s s') (hv : Agrees e v v') (hb : Agrees e b b') :
    Agrees e (ripple r s v b) (ripple r' s' v' b') := by
  have h := ((hr.inv.mul ((hs.mul hv).mul hs.inv)).mul hr).mul hb
  exact h.mul h

end

lemma factor {T : Type} (g : Perm T) :
    ∃ a b : Perm T, a * b = g ∧ a⁻¹ = a ∧ b⁻¹ = b :=
  OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.LoopCost.factor g

section

variable {J D : Type} [AddCommGroup J]

private lemma ripple_table (τ : J → Perm D) (ht : ∀ j d, τ j (τ j d) = d) (β : Perm D) :
    ∃ R V B : Perm (J × (J → D)),
      ∀ (j : J) (k : J) (a : J → D),
      ∃ a',
        ripple R (prodCongr (Equiv.subRight j) (.refl _)) V B (k,a) = (k,a') ∧
        a' 0 = τ j (β (τ j (β (a 0)))) ∧ ∀ i ≠ 0, a' i = a i := by
  classical
  let R : Perm (J × (J → D)) :=
    prodCongrRight fun k => arrowCongr (Equiv.addLeft k) (.refl D)
  let V : Perm (J × (J → D)) :=
    prodCongrRight fun k => piCongrRight fun i => τ (k - i)
  let b (i : J) := if i = 0 then β else 1
  let B : Perm (J × (J → D)) :=
    prodCongr (.refl J) (piCongrRight b)
  refine ⟨R, V, B, fun j k a => ?_⟩
  have turn (c : J → D) :
      (surround R (prodCongr (Equiv.subRight j) (.refl _)) V * B) (k,c) =
        (k, fun i => τ (j-i) (b i (c i))) := by
    ext
    all_goals simp [surround, R, V, B]
  rw [ripple, Perm.mul_apply, turn, turn]
  exact ⟨_, rfl, by simp [b], fun i hi => by simp [b, hi, ht]⟩

end

private lemma transport {X Y : Type} (e : X ≃ Y) (q : Perm Y) :
    ∃ p : Perm X, Agrees e p q :=
  ⟨(e.trans q).trans e.symm, fun _ => e.apply_symm_apply _⟩

variable {J D : Type} [AddCommGroup J] [Finite J]

lemma ripple_formula [Finite D] [Nonempty D] (σ : J → Perm D) (ht : ∀ j, (σ j)⁻¹ = σ j) :
    ∃ H : Type, Finite H ∧ Nonempty H ∧
    ∃ R V B : Perm (J × D × H), ∀ j,
      ripple R (prodCongr (Equiv.subRight j) (.refl _)) V B =
      prodCongr (.refl J) (prodCongr (σ j) (.refl H)) := by
  classical
  let τ (j : J) : Perm (D × Bool) :=
    (prodComm ..).trans <| (prodCongrRight fun b => if b then σ j else 1).trans (prodComm ..)
  let β : Perm (D × Bool) := prodCongr (.refl D) (swap true false)
  have invol (j : J) (d : D) : σ j (σ j d) = d :=
    (DFunLike.congr_fun (ht j).symm _).trans (by simp)
  obtain ⟨R,V,B,hr⟩ := ripple_table τ (by rintro j ⟨d,_|_⟩ <;> simp [τ, invol]) β
  let H := Bool × ({i : J // i ≠ 0} → D × Bool)
  let t : (J → D × Bool) ≃ D × H :=
    (piSplitAt 0 _).trans (prodAssoc ..)
  let e := prodCongr (.refl J) t.symm
  obtain ⟨R',hR⟩ := transport e R
  obtain ⟨V',hV⟩ := transport e V
  obtain ⟨B',hB⟩ := transport e B
  refine ⟨H, inferInstance, inferInstance, R', V', B', fun j => ?_⟩
  apply Equiv.ext
  rintro ⟨k,z⟩
  obtain ⟨a,rfl⟩ := t.surjective z
  apply e.injective
  have hS : Agrees e (prodCongr (Equiv.subRight j) (.refl _))
      (prodCongr (Equiv.subRight j) (.refl _)) := fun _ => rfl
  rw [hR.ripple hS hV hB]
  obtain ⟨c,hc,h0,hi⟩ := hr j k a
  change ripple R _ V B (k,t.symm (t a)) = (k,t.symm (σ j (t a).1,(t a).2))
  rw [t.symm_apply_apply, hc]
  congr 1
  apply t.injective
  rw [t.apply_symm_apply]
  have twist (d : D × Bool) :
      τ j (β (τ j (β d))) = (σ j d.1,d.2) := by
    rcases d with ⟨d,_|_⟩ <;> simp [τ,β]
  rw [twist] at h0
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => hi i i.prop))
  · have u := congrArg Prod.fst h0; exact u
  · have u := congrArg Prod.snd h0; exact u

private lemma fill (A F : Type) [Finite A] [Nonempty A] [Finite F] :
    ∃ (Q : Type) (e : A × Q ↪ F),
      Nat.card {z // z ∉ Set.range e} < Nat.card A := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite F
  let Q := Fin (Fintype.card F / Fintype.card A)
  have le : Fintype.card (A × Q) ≤ Fintype.card F := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_div_le _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨Q,e,?_⟩
  have h := Nat.card_congr (Equiv.sumCompl (· ∈ Set.range e))
  rw [Nat.card_sum, show Nat.card {x // x ∈ Set.range e} = _ from
    Nat.card_range_of_injective e.injective, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := A)] at h
  rw [Nat.card_eq_fintype_card (α := A)]
  have := Nat.mod_add_div (Fintype.card F) (Fintype.card A)
  have := Nat.mod_lt (Fintype.card F) (Fintype.card_pos (α := A))
  omega

lemma ripple_dense [Finite D] [Nonempty D] (σ : J → Perm D) (ht : ∀ j, (σ j)⁻¹ = σ j) :
    ∃ m : ℕ, ∀ (n : ℕ) (F : Type) [Finite F],
      ∃ (r v b : Perm ((Fin n → J) × (Fin n → D) × F)) (bad : Set F),
        Nat.card bad < m ^ n ∧ ∀ j k a z, z ∉ bad →
          ripple r (prodCongr (Equiv.subRight j) (.refl _)) v b (k,a,z) =
            (k, fun i => σ (j i) (a i), z) := by
  obtain ⟨H,_,_,R,V,B,ft⟩ := ripple_formula σ ht
  refine ⟨Nat.card H, fun n F _ => ?_⟩
  obtain ⟨Q,e,few⟩ := fill (Fin n → H) F
  rw [Nat.card_fun, Nat.card_fin] at few
  let T := (Fin n → J × D × H) × Q
  let ι : T ↪ (Fin n → J) × (Fin n → D) × F :=
    ⟨fun (w,c) => (fun i => (w i).1, fun i => (w i).2.1, e (fun i => (w i).2.2,c)), by
      rintro ⟨w,c⟩ ⟨w',c'⟩ hw
      simp only [Prod.mk.injEq, e.injective.eq_iff] at hw
      obtain ⟨h₁,h₂,h₃,rfl⟩ := hw
      exact Prod.ext (funext fun i =>
        Prod.ext (congrFun h₁ i) (Prod.ext (congrFun h₂ i) (congrFun h₃ i))) rfl⟩
  let onRows (p : Fin n → Perm (J × D × H)) : Perm T :=
    prodCongr (piCongrRight p) (.refl Q)
  let R' := onRows (fun _ => R)
  let V' := onRows (fun _ => V)
  let B' := onRows (fun _ => B)
  refine ⟨R'.viaEmbedding ι, V'.viaEmbedding ι, B'.viaEmbedding ι, (Set.range e)ᶜ, few,
    fun j k a z hz => ?_⟩
  let S' := onRows (fun i => prodCongr (Equiv.subRight (j i)) (.refl _))
  have hs : Agrees ι S' (prodCongr (Equiv.subRight j) (.refl _)) := fun _ => rfl
  have hp (p : Perm T) : Agrees ι p (p.viaEmbedding ι) :=
    fun _ => (p.viaEmbedding_apply ι _).symm
  rw [Set.notMem_compl_iff] at hz
  obtain ⟨⟨w,c⟩,rfl⟩ := hz
  let x : T := (fun i => (k i, a i, w i), c)
  change ripple (R'.viaEmbedding ι) _ _ _ (ι x) = _
  rw [← (hp R').ripple hs (hp V') (hp B')]
  change ι (fun i =>
    ripple R (prodCongr (Equiv.subRight (j i)) (.refl _)) V B (x.1 i), c) = _
  simp only [ft]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.Toll

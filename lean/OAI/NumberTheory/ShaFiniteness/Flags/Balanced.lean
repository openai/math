module

public import OAI.NumberTheory.ShaFiniteness.Flags.Prob

/-!
# Uniform readings and recoding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

variable {α β : Type*} {I J : Set ℕ} {r s : TapeBits → α}

lemma exists_gate_on_of_law
    (lr : Local r) (ls : Local s) (dr : DependsOn r I) (ds : DependsOn s I)
    (h : ∀ a, prob (fun w => r w = a) = prob (fun w => s w = a)) :
    ∃ g : Gate, g.On I ∧ ∀ w, r (g w) = s w := by
  obtain ⟨B,d,bi⟩ := (lr.prod ls).shrink (dr.prod ds)
  let q := Reg.raw B
  obtain ⟨u,he⟩ := q.factor d
  let R := fun b => (u b).1
  let S := fun b => (u b).2
  have er (w) : r w = R (q w) := congrArg Prod.fst (congrFun he w)
  have es (w) : s w = S (q w) := congrArg Prod.snd (congrFun he w)
  have card (a) : Nat.card {b // S b = a} = Nat.card {b // R b = a} := by
    specialize h a
    simp_rw [er, es] at h
    rw [q.balanced.prob_eq_frac (fun b => R b = a),
      q.balanced.prob_eq_frac (fun b => S b = a), frac, frac,
      div_left_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
    exact Nat.cast_injective h.symm
  let e := fun a => (Finite.card_eq.mp (card a)).some

  refine ⟨q.gate (Equiv.ofFiberEquiv e), (q.gate_on _).mono bi, fun w => ?_⟩
  rw [er, es, Reg.gate_apply, Equiv.ofFiberEquiv_map e]

lemma exists_gate_of_law (lr : Local r) (ls : Local s)
    (h : ∀ a, prob (fun w => r w = a) = prob (fun w => s w = a)) :
    ∃ g : Gate, ∀ w, r (g w) = s w := by
  obtain ⟨g, -, e⟩ := exists_gate_on_of_law lr ls (dependsOn_univ _) (dependsOn_univ _) h
  exact ⟨g,e⟩

namespace Balanced

variable (hr : Balanced r)
include hr

lemma exists_gate_on (hs : Balanced s) (dr : DependsOn r I) (ds : DependsOn s I) :
    ∃ g : Gate, g.On I ∧ ∀ w, r (g w) = s w :=
  exists_gate_on_of_law hr.isLocal hs.isLocal dr ds fun _ =>
    (hr.prob_eq _).trans (hs.prob_eq _).symm

lemma exists_gate (hs : Balanced s) : ∃ g : Gate, ∀ w, r (g w) = s w :=
  exists_gate_of_law hr.isLocal hs.isLocal fun _ => (hr.prob_eq _).trans (hs.prob_eq _).symm

omit hr in
lemma nonempty (_ : Balanced r) : Nonempty α := ⟨r default⟩

lemma card_pos : 0 < Nat.card α := Nat.card_pos_iff.mpr ⟨hr.nonempty, hr.finite⟩

lemma surjective : Function.Surjective r := fun a =>
  (prob_pos_iff (hr.isLocal.map (· = a))).mp
    (by rw [hr.prob_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr hr.card_pos))

lemma dvd_card {B : Finset ℕ} (d : DependsOn r B) : Nat.card α ∣ 2 ^ B.card := by
  have h := prob_trunc_card (d.map (· = r default))
  rw [hr.prob_eq, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hr.card_pos.ne')] at h
  refine ⟨Nat.card {x : B → Bool // r (truncBits x) = r default}, ?_⟩
  exact_mod_cast h

lemma card_pow_two : ∃ n, Nat.card α = 2 ^ n := by
  obtain ⟨_,h⟩ := hr.isLocal
  obtain ⟨n,-,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hr.dvd_card h)
  exact ⟨n,e⟩

lemma exists_reg (d : DependsOn r I) : ∃ q : Reg α, ↑q.bits ⊆ I := by
  obtain ⟨B,dB,hB⟩ := hr.isLocal.shrink d
  obtain ⟨n,hn,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hr.dvd_card dB)
  obtain ⟨C,-,hc,rfl⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset B) (by simp) hn
  obtain ⟨q,rfl⟩ := Reg.exists_bits C e
  exact ⟨q,(Finset.coe_subset.mpr hc).trans hB⟩

lemma exists_reg_fresh (B : Finset ℕ) : ∃ q : Reg α, Disjoint q.bits B := by
  obtain ⟨_,e⟩ := hr.card_pow_two
  exact Reg.exists_disjoint e B

lemma gate (g : Gate) : Balanced (fun w => r (g w)) where
  isLocal := hr.isLocal.gate _
  finite := hr.finite
  prob_eq a := (prob_gate (fun w => r w = a) g).trans (hr.prob_eq a)

lemma rename (e : ℕ ↪ ℕ) : Balanced (fun w => r (w ∘ e)) where
  isLocal := hr.isLocal.rename _
  finite := hr.finite
  prob_eq a := (prob_rename (hr.isLocal.map (· = a)) e).trans (hr.prob_eq a)

lemma equiv (e : α ≃ β) : Balanced (fun w => e (r w)) where
  isLocal := hr.isLocal.map e
  finite := letI := hr.finite; Finite.of_equiv α e
  prob_eq b := by
    simp_rw [← e.eq_symm_apply]
    rw [hr.prob_eq, Nat.card_congr e]

lemma map_of_balanced (f : α → β) (hs : Balanced s)
    (h : Balanced (fun w => f (s w))) : Balanced (fun w => f (r w)) := by
  obtain ⟨g,e⟩ := hs.exists_gate hr
  simp_rw [← e]
  exact h.gate g

lemma prod {u : TapeBits → β} (hu : Balanced u)
    (dr : DependsOn r I) (du : DependsOn u J) (d : Disjoint I J) :
    Balanced (fun w => (r w, u w)) where
  isLocal := hr.isLocal.prod hu.isLocal
  finite := letI := hr.finite; letI := hu.finite; inferInstance
  prob_eq := by
    rintro ⟨a,b⟩
    simp only [Prod.mk.injEq]
    rw [prob_and_disjoint (hr.isLocal.map (· = a)) (dr.map (· = a)) (du.map (· = b)) d,
      hr.prob_eq, hu.prob_eq, Nat.card_prod, Nat.cast_mul, mul_inv]

end Balanced

lemma balanced_of_prob_constant [Finite α] (lr : Local r)
    (h : ∀ a b, prob (fun w => r w = a) = prob (fun w => r w = b)) :
    Balanced r where
  isLocal := lr
  finite := inferInstance
  prob_eq a := by
    simpa using prob_uniform_of_symm r (fun _ => True) (by simpa using h) a

lemma balanced_subsingleton [Subsingleton α] (r : TapeBits → α) :
    Balanced r :=
  balanced_of_prob_constant ⟨∅, fun _ _ _ => Subsingleton.elim ..⟩
    fun a b => by rw [Subsingleton.elim a b]

lemma balanced_bit (i : ℕ) : Balanced (fun w => w i) :=
  (Reg.bit i).balanced

namespace Balanced

lemma map (hr : Balanced r) (f : α → β) (h : ∀ b c,
    Nat.card {a // f a = b} = Nat.card {a // f a = c}) : Balanced (fun w => f (r w)) := by
  have := hr.finite
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨e⟩ := Finite.card_eq.mp (h (f (r default)) b)
    exact ⟨_,(e ⟨_,rfl⟩).property⟩
  have := Finite.of_surjective _ onto
  refine balanced_of_prob_constant (hr.isLocal.map f) fun b c => ?_
  rw [hr.prob_eq_frac (fun a => f a = b), hr.prob_eq_frac (fun a => f a = c),
    frac, frac, h b c]

lemma map_symm (hr : Balanced r) (f : α → β)
    (h : ∀ b c, ∃ e : Equiv.Perm α, ∀ a, f a = b ↔ f (e a) = c) :
    Balanced (fun w => f (r w)) := by
  refine hr.map f fun b c => ?_
  obtain ⟨e,he⟩ := h b c
  exact Nat.card_congr (e.subtypeEquiv he)

lemma fst {u : TapeBits → α × β} (hu : Balanced u) :
    Balanced (fun w => (u w).1) := by
  classical
  exact hu.map_symm Prod.fst fun b c =>
    ⟨Equiv.prodCongr (Equiv.swap b c) (Equiv.refl _), fun a => by
      change a.1 = b ↔ (Equiv.swap b c) a.1 = c
      rw [← Equiv.eq_symm_apply]
      simp⟩

lemma snd {u : TapeBits → α × β} (hu : Balanced u) :
    Balanced (fun w => (u w).2) :=
  (hu.equiv (Equiv.prodComm ..)).fst

lemma apply {γ : α → Type*} {u : TapeBits → ∀ i, γ i} (hu : Balanced u) (i : α) :
    Balanced (fun w => u w i) := by
  classical
  refine hu.map_symm (fun f => f i) fun b c => ?_
  let e := Function.update (fun j => Equiv.refl (γ j)) i (Equiv.swap b c)
  exact ⟨Equiv.piCongrRight e, fun f => by
    change f i = b ↔ e i (f i) = c
    rw [← Equiv.eq_symm_apply]; simp [e]⟩

end Balanced

lemma prob_forall_finset {p : α → TapeBits → Prop} (lp : ∀ i, Local (p i))
    {B : α → Set ℕ} (dp : ∀ i, DependsOn (p i) (B i))
    (d : Pairwise (fun i j => Disjoint (B i) (B j))) (t : Finset α) :
    prob (fun w => ∀ i ∈ t, p i w) = ∏ i ∈ t, prob (p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      simp only [Finset.forall_mem_insert, Finset.prod_insert hi]
      rw [← ih]
      refine prob_and_disjoint (lp i) (dp i) ?_ disjoint_compl_right
      intro x y e
      apply propext
      refine forall_congr' fun j => imp_congr_ctx Iff.rfl fun hj => ?_
      have ne : i ≠ j := by rintro rfl; contradiction
      exact (dp j fun _ hk => e _ fun h => Set.disjoint_left.mp (d ne) h hk).to_iff

namespace Balanced

lemma pi [Finite α] {γ : α → Type*} {u : ∀ i, TapeBits → γ i}
    (h : ∀ i, Balanced (u i)) {B : α → Set ℕ}
    (hu : ∀ i, DependsOn (u i) (B i)) (d : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Balanced (fun w i => u i w) where
  isLocal := Local.pi fun i => (h i).isLocal
  finite := by have hf (i) := (h i).finite; infer_instance
  prob_eq a := by
    let := Fintype.ofFinite α
    have k := prob_forall_finset (fun i => (h i).isLocal.map (· = a i))
      (fun i => (hu i).map (· = a i)) d Finset.univ
    simp only [Finset.mem_univ, forall_true_left] at k
    simp_rw [funext_iff]
    rw [k, Nat.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => (h i).prob_eq _

lemma fiber_card {f : α → β} (hr : Balanced r)
    (h : Balanced (fun w => f (r w))) (b : β) :
    Nat.card {a // f a = b} * Nat.card β = Nat.card α := by
  have k := h.prob_eq b
  rw [hr.prob_eq_frac (fun a => f a = b), frac, ← one_div,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr h.card_pos.ne'), one_mul] at k
  exact_mod_cast k

lemma eq_of_finer {u : TapeBits → β} (hr : Balanced r) (hu : Balanced u)
    (h : ∀ x y, r x = r y → u x = u y) :
    ∃ e : α ≃ β × Fin (Nat.card α / Nat.card β), ∀ w, (e (r w)).1 = u w := by
  have ne := hu.nonempty
  have := hr.finite
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff _).mp
    (show Function.FactorsThrough u r from fun x y => h x y)
  have card (b : β) : Nat.card {a // f a = b} = Nat.card (Fin (Nat.card α / Nat.card β)) := by
    rw [Nat.card_fin, ← hr.fiber_card hu b, Nat.mul_div_cancel _ hu.card_pos]
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b => (Finite.card_eq.mp (card b)).some).trans
      (Equiv.sigmaEquivProd ..)), fun _ => rfl⟩

end Balanced
end OAI.NumberTheory.ShaFiniteness

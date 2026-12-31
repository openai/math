module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Slab

/-!
# Paired frequency slabs

Concatenate any number of pairs of slabs (read, rest), filling a period.
If no pairs, we include just one slab. Only the cuts between pairs and the
internal cuts are needed. No subdivisions, e.g. at scalar jumps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit

/-- Left cuts (including final cut) and internal cuts in a concatenation. -/
structure Round (n : ℕ) where
  left : Fin (n+1) → ℝ
  mid : Fin n → ℝ

namespace Round

/-- Pair index plus read (true) or rest (false). In the empty case,
a single state. -/
abbrev Segment (n : ℕ) := Fin n × Bool ⊕ { _u : Unit // n = 0 }

instance (n) : Nonempty (Segment n) := by
  cases n
  · exact ⟨.inr ⟨(), rfl⟩⟩
  · exact ⟨.inl (0,true)⟩

variable {n : ℕ} (r : Round n) (p : ℕ)

/-- Defaults to a single period starting at the unique left cut. -/
def slab : Segment n → Slab
  | .inl (i,true) => ⟨r.left i.castSucc, r.mid i⟩
  | .inl (i,false) => ⟨r.mid i, r.left i.succ⟩
  | .inr _ => ⟨r.left 0, r.left 0 + logP p⟩

structure Good : Prop where
  end_left : n ≠ 0 → r.left (Fin.last n) = r.left 0 + logP p

  pair (i) : r.left i.castSucc ≤ r.mid i ∧ r.mid i ≤ r.left i.succ

/-- Always exists including the empty case. -/
def ofPairs (p : ℕ) (a b : Fin n → ℝ) : Round n where
  left := Fin.lastCases
    (if h : 0 < n then a ⟨0,h⟩ + logP p else 0) a
  mid := b

@[simp] lemma ofPairs_left (a b : Fin n → ℝ) (i : Fin n) :
    (ofPairs p a b).left i.castSucc = a i := by simp [ofPairs]
@[simp] lemma ofPairs_mid (a b : Fin n → ℝ) :
    (ofPairs p a b).mid = b := rfl


/-- The right cut of this pair (hence end of its rest segment)
is either the next left cut or the turn of the first one. -/
lemma next_cut (a b : Fin n → ℝ) (i : Fin n) :
    (∃ j > i, (ofPairs p a b).left i.succ = a j) ∨
      (∃ j, (ofPairs p a b).left i.succ = a j + logP p) := by
  by_cases h : i.val + 1 < n
  · let j : Fin n := ⟨_,h⟩
    exact .inl ⟨j, Nat.lt_succ_self _, ofPairs_left p a b j⟩
  · have hn : 0 < n := by omega
    have e : i.succ = Fin.last n := Fin.ext (by simp; omega)
    exact .inr ⟨⟨0,hn⟩, by simp [e,ofPairs,hn]⟩

lemma good_ofPairs (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i)
    (hpair : ∀ i j, i < j → b i ≤ a j) (hend : ∀ i j, b i ≤ a j + logP p) :
    (ofPairs p a b).Good p := by
  constructor
  · intro hn
    have : 0 < n := by omega
    have e : (ofPairs p a b).left 0 = a ⟨0,this⟩ := ofPairs_left p a b ⟨0,this⟩
    rw [e]
    simp [ofPairs,this]
  · intro i
    rw [ofPairs_left, ofPairs_mid]
    refine ⟨h i, ?_⟩
    rcases next_cut p a b i with ⟨j,hj,e⟩|⟨j,e⟩ <;> rw [e]
    · exact hpair i j hj
    · exact hend i j

lemma sum_eq {M : Type*} [AddCommMonoid M] (hn : n ≠ 0) (f : Segment n → M) :
    ∑ w, f w = ∑ i, (f (.inl (i,true)) + f (.inl (i,false))) := by
  have : IsEmpty { _u : Unit // n = 0 } := ⟨fun x ↦ hn x.property⟩
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp

instance : Subsingleton (Segment 0) := by
  constructor
  rintro (⟨i,b⟩|u) (⟨j,c⟩|v)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | simp [Subsingleton.elim u v]

private lemma telescope {M : Type*} [AddCommGroup M] (f : Fin (n+1) → M) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  apply add_left_cancel (a := f 0)
  rw [← add_sub_assoc,h]
  abel

namespace Good

variable {r p} (h : r.Good p)

include h

lemma mono : Monotone r.left :=
  Fin.monotone_iff_le_succ.mpr (fun i ↦ (h.pair i).1.trans (h.pair i).2)

lemma sum_diff {M : Type*} [AddCommGroup M] (f : ℝ → M) :
    ∑ w, (f (r.slab p w).stop - f (r.slab p w).start) =
    f (r.left 0 + logP p) - f (r.left 0) := by
  by_cases hn : n = 0
  · subst n
    rw [Fintype.sum_subsingleton _ (.inr ⟨(),rfl⟩)]
    rfl

  rw [sum_eq hn, ← h.end_left hn, ← telescope (fun i ↦ f (r.left i))]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp only [slab]
  abel

lemma length_sum : ∑ w, (r.slab p w).length = logP p := by
  simpa [Slab.length] using h.sum_diff id

lemma contained (w : Segment n) :
    r.left 0 ≤ (r.slab p w).start ∧ (r.slab p w).stop ≤ r.left 0 + logP p := by
  rcases w with ⟨i,b⟩|u
  · have bot := h.mono (Fin.zero_le i.castSucc)
    have top := h.mono (Fin.le_last i.succ)
    rw [← h.end_left (Nat.ne_zero_of_lt i.isLt)]
    cases b
    · exact ⟨bot.trans (h.pair i).1,top⟩
    · exact ⟨bot,(h.pair i).2.trans top⟩
  · exact ⟨le_rfl,le_rfl⟩

variable [Fact p.Prime]

lemma start_le_stop (w : Segment n) :
    (r.slab p w).start ≤ (r.slab p w).stop := by
  rcases w with ⟨i,_|_⟩|u
  · exact (h.pair i).2
  · exact (h.pair i).1
  · exact le_add_of_nonneg_right (logP_pos p).le

lemma after_base {w k u} (hw : (r.slab p w).Hit p k u) :
    after p (r.left 0) u = k :=
  (after_eq _).mpr ⟨(h.contained w).1.trans_lt hw.1,hw.2.trans (h.contained w).2⟩

lemma cover : Slab.Cover p (r.slab p) := by
  refine ⟨fun w ↦ sub_nonneg.mpr (h.start_le_stop w), fun u ↦ ?_⟩
  let f w := after p (r.slab p w).stop u - after p (r.slab p w).start u
  have hf (w) : 0 ≤ f w := sub_nonneg.mpr (after_mono p (h.start_le_stop w))
  have sum : ∑ w, f w = 1 := by
    have := after_turn p (r.left 0) u 1
    rw [Int.cast_one,one_mul] at this
    exact (h.sum_diff (fun x ↦ after p x u)).trans (by rw [this]; ring)
  obtain ⟨w,hw⟩ : ∃ w, 0 < f w := by
    by_contra! he
    have : ∑ w, f w ≤ 0 := Finset.sum_nonpos (fun w _ ↦ he w)
    omega
  let k := after p (r.slab p w).start u
  have hit : (r.slab p w).Hit p k u := Slab.hit_iff.mpr ⟨le_rfl, sub_pos.mp hw⟩
  refine ⟨(w,k), hit, ?_⟩
  rintro ⟨w',k'⟩ hit'
  refine Prod.ext ?_ ((h.after_base hit').symm.trans (h.after_base hit))
  have : 0 < f w' :=
    sub_pos.mpr ((Slab.hit_iff.mp hit').1.trans_lt (Slab.hit_iff.mp hit').2)
  by_contra ne
  have lb : f w' ≤ ∑ w' ∈ Finset.univ.erase w, f w' :=
    Finset.single_le_sum (fun i _ ↦ hf i) (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at sum
  omega

end Good

variable {C : Type*} [AddCommGroup C] [Module ℝ C]

lemma jump_identity (hn : n ≠ 0) (f : Segment n → C) (g : Fin (n+1) → C)
    (hg : ∀ i, f (.inl (i,false)) = g i.succ)
    (τ : ℝ → ℝ) :
    ∑ w, (τ (r.slab p w).stop - τ (r.slab p w).start) • f w =
      (∑ i : Fin n,
        (τ (r.left i.castSucc) • (g i.castSucc - f (.inl (i,true))) +
        τ (r.mid i) • (f (.inl (i,true)) - g i.succ))) +
      (τ (r.left (Fin.last n)) • g (Fin.last n) - τ (r.left 0) • g 0) := by
  rw [sum_eq hn, ← telescope (fun i ↦ τ (r.left i) • g i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp only [slab,hg,sub_smul,smul_sub]
  abel

variable {r p}

open Real

lemma Good.jump_mass [Fact p.Prime] (h : r.Good p)
    (f : Segment n → C) (g : Fin (n+1) → C)
    (hg : ∀ i, f (.inl (i,false)) = g i.succ)
    (he : ∀ u, f (.inr u) = g 0)
    (h0 : g 0 = (p:ℝ) • g (Fin.last n)) :
    ∑ w, (r.slab p w).mass • f w =
      ∑ i : Fin n,
        (exp (r.left i.castSucc) • (g i.castSucc - f (.inl (i,true))) +
        exp (r.mid i) • (f (.inl (i,true)) - g i.succ)) := by

  by_cases hn : n = 0
  · subst n
    have z : g 0 = 0 := by
      have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      apply (smul_eq_zero_iff_right (sub_ne_zero.mpr hp.ne')).mp
      rw [sub_smul,one_smul]
      exact sub_eq_zero.mpr h0.symm
    rw [Fintype.sum_subsingleton _ (.inr ⟨(),rfl⟩), he, z, smul_zero]
    simp
  · unfold Slab.mass
    rw [jump_identity r p hn f g hg, h.end_left hn,exp_add,exp_logP,h0,smul_smul,
      sub_self, add_zero]

variable {V : Type*} (R : V → Round n) (a : V)

/-- Flexibility of varying individual cuts. -/
structure Wiggles : Prop where
  left (i : Fin n) :
    ∃ b, (R b).left i.castSucc ≠ (R a).left i.castSucc ∧
      (∀ j : Fin n, j ≠ i → (R b).left j.castSucc = (R a).left j.castSucc) ∧
      (R b).mid = (R a).mid
  mid (i : Fin n) :
    ∃ b, (R b).mid i ≠ (R a).mid i ∧
      (∀ j, j ≠ i → (R b).mid j = (R a).mid j) ∧
      (∀ j : Fin n, (R b).left j.castSucc = (R a).left j.castSucc)


namespace Wiggles
variable {R a}

private lemma isolate
    (h : Wiggles R a) (τ : ℝ → ℝ) (ht : Function.Injective τ)
    (x y : Fin n → C) (c : C)
    (e : ∀ b, (∑ i : Fin n, (τ ((R b).left i.castSucc) • x i + τ ((R b).mid i) • y i)) + c = 0)
    (i : Fin n) : x i = 0 ∧ y i = 0 := by
  have aux b
      (hx : ∀ j : Fin n, j ≠ i → (R b).left j.castSucc = (R a).left j.castSucc)
      (hy : ∀ j, j ≠ i → (R b).mid j = (R a).mid j) :
      τ ((R b).left i.castSucc) • x i + τ ((R b).mid i) • y i =
      τ ((R a).left i.castSucc) • x i + τ ((R a).mid i) • y i := by
    have eq := add_right_cancel ((e b).trans (e a).symm)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      sub_eq_zero] at eq
    · exact eq
    · exact fun j _ hj ↦ by rw [hx _ hj,hy _ hj,sub_self]
  constructor
  · obtain ⟨b,hb,hx,hy⟩ := h.left i
    have := aux b hx (fun _ _ ↦ by rw [hy])
    rw [hy,add_left_inj, ← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero_iff_right (sub_ne_zero.mpr (ht.ne hb))).mp this
  · obtain ⟨b,hb,hy,hx⟩ := h.mid i
    have := aux b (fun j _ ↦ hx j) hy

    rw [hx,add_right_inj, ← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero_iff_right (sub_ne_zero.mpr (ht.ne hb))).mp this

variable [Fact p.Prime]

private lemma separate (h : Wiggles R a) (hR : ∀ b, (R b).Good p)
    (τ : ℝ → ℝ) (ht : Function.Injective τ) (k d : ℝ)
    (hk : ∀ x, τ (x + logP p) = τ x * k + d)
    (f : Segment n → C)
    (hzero : ∀ b, ∑ w, (τ ((R b).slab p w).stop - τ ((R b).slab p w).start) • f w = 0) :
    f = 0 := by
  suffices kst : ∃ c, ∀ w, f w = c by
    obtain ⟨c,hc⟩ := kst
    have := hzero a
    simp_rw [hc] at this
    rw [← Finset.sum_smul, (hR a).sum_diff] at this
    rw [(smul_eq_zero_iff_right (sub_ne_zero.mpr (ht.ne
      (lt_add_of_pos_right _ (logP_pos p)).ne'))).mp this] at hc
    exact funext hc
  cases n with
  | zero => exact ⟨f (.inr ⟨(),rfl⟩), fun _ ↦ congrArg f (Subsingleton.elim ..)⟩
  | succ n =>
    let g : Fin (n+1+1) → C :=
      Fin.cases (k • f (.inl (Fin.last n,false))) (fun i ↦ f (.inl (i,false)))
    have h0 : g 0 = k • g (Fin.last _) := rfl
    have hg (i) : f (.inl (i,false)) = g i.succ := by simp [g]

    have eq (i : Fin (n+1)) : g i.castSucc = f (.inl (i,true)) ∧
        f (.inl (i,true)) = g i.succ := by
      rw [← sub_eq_zero, ← sub_eq_zero (a := f (.inl (i,true)))]
      refine h.isolate τ ht (fun i ↦ g i.castSucc - f (.inl (i,true)))
        (fun i ↦ f (.inl (i,true)) - g i.succ)
        (d • g (Fin.last _)) (fun b ↦ ?_) i
      have := hzero b
      rw [jump_identity (hn := Nat.succ_ne_zero _) (hg := hg),
        (hR b).end_left (Nat.succ_ne_zero _), hk, h0, smul_smul, add_smul, add_sub_cancel_left] at this
      exact this
    have flat (i) : g i = g 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← (eq i).2, ← (eq i).1, ih]
    refine ⟨g 0, ?_⟩
    rintro (⟨i,_|_⟩ | u)
    · rw [hg,flat]
    · exact (eq i).2.trans (flat _)
    · exact (Nat.succ_ne_zero _ u.property).elim

lemma separate_length (h : Wiggles R a) (hR : ∀ b, (R b).Good p)
    {f : Segment n → C}
    (e : ∀ b, ∑ w, ((R b).slab p w).length • f w = 0) :
    f = 0 :=
  h.separate hR id Function.injective_id 1 (logP p) (by simp) f e

lemma separate_mass (h : Wiggles R a) (hR : ∀ b, (R b).Good p)
    {f : Segment n → C}
    (e : ∀ b, ∑ w, ((R b).slab p w).mass • f w = 0) :
    f = 0 :=
  h.separate hR exp Real.exp_injective p 0 (by simp [exp_add,exp_logP]) f e

end Wiggles
end Round
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

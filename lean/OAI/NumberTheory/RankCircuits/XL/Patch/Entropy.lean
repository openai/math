module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Active
import OAI.NumberTheory.RankCircuits.XL.Patch.Det

/-! Entropy forces eigenvectors over sparse spectra. -/

namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)
variable {α β : Type} (t : Tone α β) (f : α → A)

namespace Dry

variable (p)

def stack (s : Set (Tag β)) : Submodule ℤ_[p] A :=
  Submodule.span _ (stain p f '' (t.tag ⁻¹' s))

variable {p t f}

theorem stack_mem {s : Set (Tag β)} {l} (h : t.tag l ∈ s) :
    stain p f l ∈ stack p t f s :=
  Submodule.subset_span ⟨_, h, rfl⟩

theorem stack_le {s : Set (Tag β)} {P : Submodule ℤ_[p] A}
    (h : ∀ l, t.tag l ∈ s → stain p f l ∈ P) :
    stack p t f s ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

variable {ev act} {n : ℕ} (h : Dry ev act t f n)
include h

section
variable [LinearOrder β]

theorem eliminate {l} (b : Bright act t f l) {g : A}
    (hg : g ∈ stack p t f (Set.Ici (t.tag l))) (ha : act g = 0) :
    g ∈ stack p t f (Set.Ioi (t.tag l)) := by
  let P := stack p t f (Set.Ioi (t.tag l))
  have sub : stack p t f (Set.Ici (t.tag l)) ≤
      (ℤ_[p] ∙ stain p f l) ⊔ P := by
    refine stack_le fun k hk => ?_
    rcases lt_or_eq_of_le (Set.mem_Ici.mp hk) with hlt | he
    · exact Submodule.mem_sup_right (stack_mem hlt)
    obtain ⟨hm, u, hu⟩ := h.ties (congrArg Tag.mass he.symm) (congrArg Tag.tail he.symm)
    refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨(u : ℤ_[p]), rfl⟩,
      _, ?_, add_sub_cancel ..⟩
    rw [hm] at hu
    exact Weight.deep_le (fun _ hx => stack_mem (t.tag_lt_of_mass_lt hx)) hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (sub hg)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨x, hp, hx⟩ := b
  have sub' : P ≤ LinearMap.ker (act.toLinearMap.flip x) :=
    stack_le hp
  have hz' : act z x = 0 := sub' hz
  rw [map_add, map_smul] at ha
  have he := DFunLike.congr_fun ha x
  rw [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz', add_zero] at he

  have hc : (p.val : ℤ_[p]) ∣ c := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    exact fun hu => hx (hu.smul_eq_zero.mp he)
  refine add_mem ?_ hz
  obtain ⟨d, rfl⟩ := hc
  rw [mul_comm, mul_smul]
  apply Submodule.smul_mem
  simpa [Algebra.smul_def] using
    (stack_mem (p := p) (t := t) (f := f) (s := Set.Ioi (t.tag l)) (t.tag_cons_gt none l))

end

theorem dvd_eval (l : Line α) :
    (p.val : ℤ_[p]) ^ l.length ∣ ev (stain p f l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [stain_cons, map_mul, List.length_cons, pow_succ']
    exact mul_dvd_mul ((PadicInt.norm_lt_one_iff_dvd _).mp (h.small_drop i)) ih

variable [Finite α] [Finite β]

section
variable [LinearOrder β] {g : A} {E : ℕ}
variable (he : ev g = p.val ^ E)
include he

theorem advance (s : Set (Tag β)) (hg : g ∈ stack p t f s) :
    ∃ r ∈ t.low (E * t.bound + 1), r ∈ s ∧ g ∈ stack p t f (Set.Ici r) := by
  let L := t.low (E * t.bound + 1)
  have hn : (L ∩ s).Nonempty := by
    by_contra hn
    let P : Ideal ℤ_[p] := Ideal.span {(p.val : ℤ_[p]) ^ (E+1)}
    have sub : stack p t f s ≤ Submodule.comap ev.toLinearMap P := by
      refine stack_le fun l hl => ?_
      have hlen : E+1 ≤ l.length := by
        by_contra! hs
        exact hn ⟨t.tag l, ⟨Nat.lt_add_one_of_le ((t.mass_le _).trans
          (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hs))), Set.mem_range_self _⟩, hl⟩
      exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ hlen).trans (h.dvd_eval _))
    have hd := (Ideal.mem_span_singleton.mp (show ev g ∈ P from sub hg))
    rw [he, pow_succ] at hd
    apply (PadicInt.prime_p (p := p.val)).not_isUnit
    rw [isUnit_iff_dvd_one]
    obtain ⟨a, ha⟩ := hd
    refine ⟨a, mul_left_cancel₀ (pow_ne_zero E PadicInt.prime_p.ne_zero) ?_⟩
    rw [mul_one, ←mul_assoc]
    exact ha
  obtain ⟨r, ⟨hr, hs⟩, hm⟩ := Set.exists_min_image _ id ((t.low_finite _).inter_of_left _) hn
  refine ⟨r, hr, hs, stack_le ?_ hg⟩
  intro l hl
  refine stack_mem ?_

  rcases lt_or_ge (t.tag l).mass (E * t.bound + 1) with hm' | hm'
  · exact hm _ ⟨⟨hm', Set.mem_range_self _⟩, hl⟩
  · exact (Tag.lt_of_mass_lt (hr.1.trans_le hm')).le

/-- A relation with bounded-content specialization must silence some low
label no matter how many labels are present. -/
theorem dull (ha : act g = 0) :
    ∃ l, t.mass l ≤ E * t.bound ∧ ¬ Bright act t f l := by
  let s := t.low (E * t.bound + 1) ∩ {r | g ∈ stack p t f (Set.Ici r)}
  have hn : s.Nonempty := by
    have hg : g ∈ stack p t f Set.univ := by
      have : g ∈ t.deep p f 0 := by rw [Weight.deep_zero, h.gen]; trivial
      exact Weight.deep_le (fun _ _ => stack_mem (Set.mem_univ _)) this
    obtain ⟨r, hr, _, hg⟩ := h.advance he _ hg
    exact ⟨r, hr, hg⟩
  obtain ⟨_, ⟨⟨hlo, l, rfl⟩, hg⟩, hm⟩ :=
    Set.exists_max_image s id ((t.low_finite _).inter_of_left _) hn
  refine ⟨l, Nat.lt_succ_iff.mp hlo, fun b => ?_⟩
  obtain ⟨r, hr, hlt, hg'⟩ := h.advance he _ (h.eliminate b hg ha)
  exact (hm r ⟨hr, hg'⟩).not_gt hlt

end

end Dry

variable [Finite α] [Finite β]

public def Tone.cost (B N : ℕ) : ℕ :=
  B * (N * B * t.bound * (2 * ((t.bound + 1)*t.bound) + 1)^Nat.card β)

variable {ev act t f} {n : ℕ}

/-- Entropy of degree better than the number d of color dimensions, together
with small crown, forces arbitrarily thick eigenvectors at any augmentation.
Here only a single scale (at sufficiently high entropy) is needed at a time.
Unlike a qualitative flatness/support argument this gives uniform control
of the finite stage, and doesn't require lower bounds on algebra complexity.
-/
public theorem Dry.eigen [Finite X] (h : Dry ev act t f n) (B N : ℕ)
    (hB : Nat.card (crown ev act) ≤ B)
    (hX : p.val ^ (t.cost B N * (n+1)^Nat.card β) < Nat.card X) :
    ∃ x : X, p.val ^ N • x ≠ 0 ∧ ∀ a, act a x = ev a • x := by
  by_contra! hv
  let := Fintype.ofFinite β
  let := LinearOrder.lift' _ (Fintype.equivFin β).injective
  obtain ⟨g, he, ha⟩ := det_trick ev act _ B hB h.sep (p.val ^ N) (by
    intro x hx
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    by_contra hn
    obtain ⟨_, hbad⟩ := hv x hn
    exact hbad (hx _))
  rw [← pow_mul] at he
  obtain ⟨l, hl, hb⟩ := h.dull he ha
  have thin := t.boundary _ _ _ h.active_subset l hl (fun _ hm => hb (h.active_prefix hm))

  apply hX.not_ge
  have bound : Nat.card (crown ev act) ≤ p.val ^ B :=
    hB.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.property.two_le _))
  rw [Tone.cost, mul_assoc, mul_assoc (N * B * _), ← mul_pow, pow_mul]
  refine h.card_le.trans ((Nat.pow_le_pow_left bound _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos p.property.pos) (thin.trans ?_)))
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  generalize t.bound = k
  rw [add_mul _ _ (n+1), one_mul, mul_assoc 2, mul_right_comm (k+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (by rw [add_mul, mul_add, mul_comm k n, one_mul]; omega))) (by omega)

end
end OAI.NumberTheory.RankCircuits.XL.Wash

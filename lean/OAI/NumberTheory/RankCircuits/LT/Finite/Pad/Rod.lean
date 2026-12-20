module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Guide
public import OAI.NumberTheory.RankCircuits.LT.Base.Deck

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L)

private lemma eigen (hd : t.d = 3) (ζ : L) (h : ζ^2 + ζ + 1 = 0)
    (hfix : t.job ζ = ζ) :
    ∃ x : L, x ≠ 0 ∧ t.job x = ζ*x := by
  obtain ⟨y, hy⟩ : ∃ y, t.job y ≠ y := by
    by_contra! h
    have e : t.σ = 1 := RingEquiv.ext h
    rw [← t.order, e, orderOf_one] at hd
    contradiction
  let z := t.job y - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hy
  have h0 : t.job (t.job z) + t.job z + z = 0 := by
    have h3 := t.job_d y
    rw [hd] at h3
    change t.job (t.job (t.job y)) = y at h3
    simp only [z, map_sub, h3]
    ring
  by_cases e : t.job z + (1+ζ)*z = 0
  · refine ⟨z^2, pow_ne_zero _ hz, ?_⟩
    rw [map_pow, eq_neg_of_add_eq_zero_left e]
    linear_combination z^2*h
  refine ⟨_, e, ?_⟩
  rw [map_add, map_mul, map_add, map_one, hfix]
  linear_combination h0 - z*h

private lemma cubic (hd : t.d = 3) (ζ : L) (h : ζ^2 + ζ + 1 = 0)
    (hfix : t.job ζ = ζ) :
    ∃ e : L, e + t.job e + t.job (t.job e) = 1 ∧
      e * t.job e + (e + t.job e) * t.job (t.job e) = 0 := by
  obtain ⟨x, hx, hx'⟩ := eigen t hd ζ h hfix
  let y := x⁻¹
  have hxy : x*y = 1 := mul_inv_cancel₀ hx
  have hy : t.job y = -(ζ+1)*y := by
    unfold y
    have hz : ζ⁻¹ = -(ζ+1) := inv_eq_of_mul_eq_one_right (by linear_combination -h)
    rw [map_inv₀, hx', mul_inv, hz]
  let e := (1+x+y)/3
  have h1 : t.job e = (1+ζ*x-(ζ+1)*y)/3 := by
    simp only [e,map_div₀,map_add,map_one,map_ofNat,hx',hy,neg_mul,sub_eq_add_neg]
  have h2 : t.job (t.job e) = (1-(ζ+1)*x+ζ*y)/3 := by
    rw [h1]
    simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat, hfix, hx', hy]
    linear_combination (x+y)/3*h
  refine ⟨e, ?_, ?_⟩
  · rw [h2,h1]
    unfold e
    ring
  rw [h2,h1]
  unfold e
  linear_combination -(x-y)^2 / 9 * h - hxy/3

structure Rod where
  e : L
  f : L
  shape :
    (t.d = 2 ∧ e + t.job e = 1 ∧ e * t.job e = 1 ∧ f = (2-e)/3) ∨
    (t.d = 3 ∧ e + t.job e + t.job (t.job e) = 1 ∧
     e * t.job e + (e + t.job e) * t.job (t.job e) = 0 ∧ f = e)

theorem rod_exists (hg : t.Guided) : Nonempty (Rod t) := by
  obtain ⟨ζ,h,(⟨hd,h'⟩|⟨hd,h'⟩)⟩ := hg
  · have e : (t.job ζ)^2 + t.job ζ + 1 = 0 := by
      rw [← map_pow, ← map_add, ← map_one t.job, ← map_add, h, map_zero]
    have hsum : ζ + t.job ζ + 1 = 0 := by
      apply (mul_eq_zero.mp (_ : (t.job ζ - ζ) * (ζ + t.job ζ + 1) = 0)).resolve_left
        (sub_ne_zero.mpr h')
      linear_combination e-h
    refine ⟨-ζ, _, .inl ⟨hd, ?_, ?_, rfl⟩⟩
    · rw [map_neg]; linear_combination -hsum
    rw [map_neg]
    linear_combination ζ*hsum - h
  · obtain ⟨e,h1,h2⟩ := cubic t hd ζ h h'
    exact ⟨e,e,.inr ⟨hd,h1,h2,rfl⟩⟩

def Crossed (a b : L) : Prop :=
  ∀ i < t.d, ∑ j ∈ Finset.range t.d, t.deck j (a * t.deck i b) = if i = 0 then 1 else 0

variable {t} (r : Rod t)

lemma Rod.total : ∑ j ∈ Finset.range t.d, t.deck j r.e = 1 := by
  rcases r.shape with ⟨hd,h,_⟩|⟨hd,h,_⟩ <;>
    rw [hd] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Flight.deck_iterate] <;>
    exact h

lemma Rod.turn : ∃ n : ℕ, r.e = r.f + n • (t.job r.f - r.f) := by
  rcases r.shape with ⟨_,h,_,hf⟩|⟨_,_,_,hf⟩
  · use 2
    rw [hf,map_div₀,map_sub,map_ofNat,map_ofNat,two_smul]
    linear_combination (2/3)*h
  · exact ⟨0, by simp [hf]⟩

private lemma cross2 {a b : L} (hd : t.d = 2)
    (h : a*b + t.job a * t.job b = 1)
    (h' : a*t.job b + t.job a*b = 0) : Crossed t a b := by
  have h2 : t.job (t.job b) = b := by have := t.job_d b; rw [hd] at this; exact this
  intro i hi
  rw [hd] at hi ⊢
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl|rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Flight.deck_zero, RingHom.id_apply, Flight.deck_one, map_mul, h2] <;>
    assumption

lemma Rod.crossed : Crossed t r.e r.f ∧ Crossed t r.f r.e := by
  rcases r.shape with ⟨hd,h,hp,hf⟩|⟨hd,h,hp,hf⟩
  · have h1 : r.e*r.f + t.job r.e * t.job r.f = 1 := by
      rw [hf, map_div₀, map_sub, map_ofNat, map_ofNat]
      linear_combination (1-r.e-t.job r.e)/3*h + 2/3*hp
    have h2 : r.e*t.job r.f + t.job r.e*r.f = 0 := by
      rw [hf, map_div₀, map_sub, map_ofNat, map_ofNat]
      linear_combination 2/3*h - 2/3*hp
    exact ⟨cross2 hd h1 h2, cross2 hd (by linear_combination h1) (by linear_combination h2)⟩
  rw [hf,and_self]
  have h3 : t.job (t.job (t.job r.e)) = r.e := by
    have := t.job_d r.e; rw [hd] at this; exact this
  intro i hi
  rw [hd] at hi ⊢
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl|rfl|rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Flight.deck_iterate,
      Function.iterate_succ_apply', Function.iterate_zero_apply, map_mul, h3] <;>
    split_ifs <;> try contradiction
  · linear_combination (r.e+t.job r.e+t.job (t.job r.e)+1)*h - 2*hp
  · linear_combination hp
  · linear_combination hp

end Pad

end OAI.NumberTheory.RankCircuits.LT

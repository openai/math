module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Support
public import OAI.NumberTheory.Langlands.Tensor.Branching.Wire
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Leg lengths for envelope support
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir.Supports

open Classical Finset

variable {X K : Type} [Field K] {a : Atlas X} {τ : Tariff K}
  {s : Reservoir a τ} {q : Price X K} (hq : s.Supports q)
  (x y : X)

include hq

private theorem compare (u v : Test X K) (b : ℝ)
    (h : ∀ j (d : Deck (a.I j)) p, s.admits j p → ∀ z,
      p (d.twist (a.f j) (v*z)) ≤ p (d.twist (a.f j) (u*z)) + ↑(d.mass*b)) :
    q v ≤ q u + ↑b := by
  refine (hq.inherits (show s.env.Increase u v (↑b) from ?_)).eval
  intro z
  refine le_add_real fun r hr => Rate.env_le ?_
  obtain ⟨C,hC,k⟩ := s.rate_of_lt hr
  refine ⟨C,hC,fun j d p hp => (h j d p hp z).trans ?_⟩
  refine (add_le_add (k j d p hp) le_rfl).trans ?_
  rw [←WithBot.coe_add,WithBot.coe_le_coe]
  exact le_of_eq (by ring)

public theorem gap_eq
    (hp : ∀ j, (a.f j).page x = (a.f j).page y)
    (r : ℝ)
    (h : ∀ j p, s.admits j p → ∀ i,
      p.gap τ ((a.f j).atSite i x) ((a.f j).atSite i y) = r) :
    q.gap τ x y = r := by
  let w : Test X K := wire x y
  let l := r * Real.log 2
  have e (j) (d : Deck (a.I j)) (p) (ha : s.admits j p) (z : Test X K) :
      p (d.twist (a.f j) (w * z)) = p (d.twist (a.f j) z) + ↑(d.mass*l) := by
    have hw (u) (hu : (a.f j).page u ≠ (a.f j).page x) (i k) :
        (wireFmt x y).eqAt u i k := by
      simp [wireFmt]
      grind
    have hi (i) :
        p (Test.mk ((wireFmt x y).map (d.site (a.f j) i)) (fun _ => 1)) = ↑l := by
      rw [map_wireFmt]
      change p (wire _ _) = _
      rw [price_wire _ _ (s.law ha) s.na,Deck.site,Deck.site,h _ _ ha]
    unfold w wire
    rw [d.twist_mul_page _ hw, (s.law ha).mul, (s.law ha).mul_many]
    simp_rw [hi]
    rw [sum_const, card_univ, Deck.mass, ←nsmul_eq_mul, WithBot.coe_nsmul, add_comm]
  have u : q w ≤ q 1 + ↑l :=
    compare hq _ _ _ (fun j d p ha z => by rw [e j d p ha,one_mul])
  have v : q 1 ≤ q w + ↑(-l) :=
    compare hq _ _ _ (fun j d p ha z => by
      rw [one_mul,e j d p ha,add_assoc,←WithBot.coe_add,mul_neg,add_neg_cancel,
        WithBot.coe_zero,add_zero])
  simp only [hq.law.one,zero_add,w,price_wire _ _ hq.law s.na,
    ←WithBot.coe_add,← WithBot.coe_zero,WithBot.coe_le_coe,l] at u v
  exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    (u.antisymm (by linarith))

public theorem gap_zero
    (h : ∀ j, ∃ c, ∀ i, (a.f j).atSite i x = c ∧ (a.f j).atSite i y = c) :
    q.gap τ x y = 0 := by
  have u : q (wire x y) ≤ ((0:ℝ) : WithBot ℝ) := by
    refine (hq.le _).trans (Rate.env_le ?_)
    refine ⟨a.radius x,s.radius_nonneg _,fun j d p ha => ?_⟩
    obtain ⟨c,hc⟩ := h j
    refine (d.twist_bound _ (s.law ha) s.na c (wireFmt x y) _).trans ?_
    rw [τ.vec_eq,s.na,soft_const le_rfl,τ.charge_one,zero_mul,WithBot.coe_zero,
      add_zero,smul_zero,zero_add,WithBot.coe_le_coe,mul_zero,zero_add]
    have k (z) (hz : z ∈ (wireFmt x y).support) (w : d.P) :
        p.gap τ c (d.site (a.f j) w z) = 0 := by
      have : z ∈ ({x,y} : Finset X) :=
        Format.on_iff.mp (Format.on_diag (insert_nonempty _ _)) hz
      rw [Deck.site]
      rcases mem_insert.mp this with rfl|hy
      · rw [(hc _).1,(s.law ha).gap_self]
      · rw [mem_singleton.mp hy,(hc _).2,(s.law ha).gap_self]
    rw [sum_eq_zero, add_zero]
    · refine mul_le_mul ?_ d.log_le_err (Real.log_nonneg
        (by exact_mod_cast Fintype.card_pos)) (s.radius_nonneg _)
      obtain ⟨i⟩ := a.existsIndex j
      rw [p.gap_comm, ←(hc i).1]
      exact s.bound ha i x
    · exact fun w _ => sum_eq_zero fun z hz => by rw [k z hz w,zero_mul]
  rw [price_wire _ _ hq.law s.na,WithBot.coe_le_coe] at u
  exact le_antisymm (nonpos_of_mul_nonpos_left u (Real.log_pos (by norm_num)))
    (hq.law.gap_nonneg ..)

end OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir.Supports

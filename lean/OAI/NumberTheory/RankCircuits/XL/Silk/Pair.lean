module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Probe
public import OAI.NumberTheory.RankCircuits.XL.Silk.Twist

/-! # A test pair -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

lemma Cuts.pair (c : Cuts V K R) (h : Noeth R R) (hn : 0 < n)
    (r : CutRoot V K n f) (hf : f ∈ R) :
    ∃ x, Lace R n (1 + ⌜x⌝) f := by
  obtain ⟨x,hx,g⟩ := c.sweep h hn r hf
  obtain ⟨xk,t⟩ := (c.mem_vest hn r.mem).mp hx
  refine ⟨x,c.box,hn,by silk,r.ne,le_antisymm ?_ ?_⟩
  · intro b hb
    have w : b/f ∈ R := g _ (by silk [c.le,c.safe]) (fun v ⟨hv,p⟩ => by
      mist only [p,c.bound hv (by silk : b ∈ R),c.bound hv (by silk : b*x^n ∈ R)])
    silk [r.ne]
  · rw [Span.le_div]
    intro a ha
    refine c.mem.mpr ⟨by silk [c.le,c.safe],fun v hv => (c.mem_disk hv).mp ?_⟩
    have split : x ∈ disk v ∨ x⁻¹ ∈ disk v := by
      rw [c.mem_disk hv,c.mem_disk hv]
      mist only
    silk [c.le_disk hv,local_disk (c.ultra v hv),
      mul_pow (disk v) ⌜x⌝ n]

lemma Lace.cartier (h : Lace R n M f) (l : Local R m) (k : Safe K) (le : R ≤ K)
    (miss : ¬dart R n M f ≤ m) : Cartier K R n f := by
  obtain ⟨x,hx,u⟩ := h.dart_witness l.prime miss
  have g : UnitAt R (x ^ n / f) := by silk [h.pay hx]
  refine ⟨x⁻¹,k.inv (le (h.pocket.le hx)),?_⟩
  rw [inv_pow, ← div_eq_mul_inv, ← inv_div]
  exact g.inv

namespace Sheet

variable {w : Twist} {σ : F ≃+* F}

lemma cartier (s : Sheet V K R m) (hn : 0 < n)
    (act : ∀ x ∈ R, σ x ∈ R)
    (u : Unlaces R m σ n w)
    (p : CutRoot V K n f) (q : CutRoot V K n (w.run σ f)) :
    Cartier K R n (w.run σ f) := by
  have k := s.cuts.safe
  have l := s.cuts.le
  have r := s.cuts.box
  obtain ⟨t,ht,nt,_⟩ := s.cuts.fraction p.mem
  have z : f * t ^ n ∈ R := by silk
  have y := l (w.mem r act ht)
  have g := q.twist k (w.ne σ nt) y
  refine Cartier.untwist k y ?_
  rw [← w.shift] at g ⊢
  obtain ⟨_,h⟩ := s.cuts.pair s.noeth hn (p.twist k nt (l ht)) z
  obtain ⟨_,h'⟩ := s.cuts.pair s.noeth hn g (w.mem r act z)
  exact h'.cartier s.point k l (u h h')

lemma cartier_scalar (s : Sheet V K R m) (hn : 0 < n)
    (act : ∀ x ∈ R, σ x ∈ R)
    (u : Unlaces R m σ n (Twist.scalar n))
    (p : CutRoot V K n f) (q : CutRoot V K n (σ f)) :
    Cartier K R n (σ f / f) := by
  have k := s.cuts.safe
  have g : CutRoot V K n (σ f / f) := by
    rw [div_eq_mul_inv]
    exact q.mul k (p.inv k)
  refine Cartier.untwist k p.mem ?_
  rw [← Twist.scalar_eq hn σ p.ne]
  exact s.cartier hn act u p (by
    rw [Twist.scalar_eq hn σ p.ne]
    exact g.twist k p.ne p.mem)

lemma cartier_norm (s : Sheet V K R m) (hn : 0 < n) {r : ℕ}
    (act : ∀ x ∈ R, σ x ∈ R)
    (u : Unlaces R m σ n (Twist.norm r))
    (h : ∀ i : ℕ, CutRoot V K n ((σ ^ i) f)) :
    Cartier K R n (∏ i ∈ Finset.range r, (σ ^ i) f) :=
  s.cartier (f := f) hn act u (by simpa using h 0)
    (CutRoot.prod s.cuts.safe (fun i _ => h i))

end Sheet

end OAI.NumberTheory.RankCircuits.XL.Silk

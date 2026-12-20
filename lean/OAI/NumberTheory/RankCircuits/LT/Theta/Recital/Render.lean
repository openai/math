module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Theme

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}


namespace Theta.Duet

/-- Asserts the summand evaluates to `a`, using any hit for `δ` and using
zero on misses. -/
structure Render (t : Duet K L) (δ : (Ade K)ˣ)
    (f : (Ade L)ˣ → L → ℂ) (a : ℂ) : Prop where
  summable (h) : Summable (f h)
  cont : Continuous (fun h => ∑' x, f h x)
  hit {h} : t.Hit δ h → t.beat (fun u => ∑' x, f (h*u.val) x) = a
  miss : (¬ ∃ h, t.Hit δ h) → a = 0

variable {t : Duet K L} {δ : (Ade K)ˣ}
variable {f g : (Ade L)ˣ → L → ℂ} {a c : ℂ}

lemma render_zero : t.Render δ (fun _ _ => 0) 0 where
  summable _ := summable_zero
  cont := by simp; exact continuous_const
  hit _ := by simp
  miss _ := rfl

lemma Render.cont_left (p : t.Render δ f a) (h : (Ade L)ˣ) :
    Continuous (fun u : t.circle => ∑' x, f (h*u.val) x) :=
  p.cont.comp (continuous_const.mul continuous_subtype_val)

lemma Render.add (p : t.Render δ f a) (q : t.Render δ g c) :
    t.Render δ (fun h x => f h x + g h x) (a+c) where
  summable h := (p.summable h).add (q.summable h)
  cont := by simp_rw [(p.summable _).tsum_add (q.summable _)]; exact p.cont.add q.cont

  hit m := by
    simp_rw [(p.summable _).tsum_add (q.summable _)]
    rw [Amp.eval_add _ (p.cont_left _) (q.cont_left _),p.hit m,q.hit m]
  miss n := by rw [p.miss n,q.miss n,add_zero]

lemma Render.mul (p : t.Render δ f a) (c : ℂ) :
    t.Render δ (fun h x => c * f h x) (c*a) where
  summable h := (p.summable h).mul_left c
  cont := by simp_rw [tsum_mul_left]; exact continuous_const.mul p.cont
  hit m := by
    simp_rw [tsum_mul_left]
    rw [Amp.eval_left _ _ (p.cont_left _),p.hit m]
  miss n := by rw [p.miss n,mul_zero]

lemma render_sum {I : Type} (S : Finset I)
    {f : I → (Ade L)ˣ → L → ℂ} {a : I → ℂ} (p : ∀ i, t.Render δ (f i) (a i)) :
    t.Render δ (fun h x => ∑ i ∈ S, f i h x) (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (show t.Render δ (fun _ _ => 0) 0 from render_zero)
  | @insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (p i).add ih

lemma Render.change (p : t.Render δ f a) (e : ∀ h x, f h x = g h x) (eq : a = c) :
    t.Render δ g c := by
  rwa [← show f = g from funext fun h => funext (e h), ← eq]

lemma Render.compare (p : t.Render δ f a) (q : t.Render δ g c)
    (e : ∀ h x, f h x = g h x) : a = c := by
  by_cases m : ∃ h, t.Hit δ h
  · obtain ⟨h,m⟩ := m
    rw [← (p.change e rfl).hit m, q.hit m]
  rw [p.miss m,q.miss m]

lemma Render.transmit (p : t.Render δ f a) (ε : (Ade K)ˣ) (s : (Ade L)ˣ)
    (n : t.Hit ε s) :
    t.Render (δ*ε) (fun h => f (s⁻¹ * h)) a where
  summable _ := p.summable _
  cont := p.cont.comp (continuous_const.mul continuous_id')
  hit {h} m := by
    have m' := m.mul n.inv
    rw [mul_inv_cancel_right,mul_comm h] at m'
    simp_rw [← mul_assoc]
    exact p.hit m'
  miss ne := p.miss (mt (n.exists_mul_iff δ).mpr ne)

lemma Baton.render [CFT.Post] (b : t.Baton) (j : GL2 (Ade K)) :
    t.Render (det j) (b.string j) (b.theta j) where
  summable := b.summable_string j
  cont := (b.score continuous_const continuous_id').continuous
  hit m := by simpa only [Baton.harp_def] using (b.hit m).symm
  miss := fun n => b.miss n

end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT

module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Flags.Loss
public import OAI.NumberTheory.RankCircuits.Leaf.Descent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Arena
variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- A terse positive rule for closure through small-depth segment networks. -/
structure Kiln (p : V.Pt → Prop) : Prop where
  const (t) : p (V.const t)
  add {x y} : p x → p y → p (x+y)
  smul {x} : p x → ∀ t : g.R, p (t • x)
  clip {x} : p x → ∀ t, p (x.clip t)
  closed (x) : (∀ ε, 0 < ε → ∃ y, p y ∧ x.d y ≤ ε) → p x
  stack {I : NSA.Obj.{0}} [Testable I] (x : I → V.Pt) (r : I → ℕˢ) (a : I → Prop) :
    Legal x → Legal r → Legal a →
    (∀ i, a i → g.Mod (r i)) →
    (∀ i, a i → p (x i) ∨ ∃ j k t, a j ∧ a k ∧ r j < r i ∧ r k < r i ∧
      0 ≤ t ∧ t ≤ 1 ∧ x i = (x j).seg (x k) t) →
    ∀ i, a i → p (x i)

/-- A legal convex function with the listed closure properties has a kiln of zeros. -/
theorem Kiln.of_convex {L : V.Pt → g.R}
    (legal_L : Legal L) (convex_L : Convex L) (nonneg : ∀ x, 0 ≤ L x)
    (zero_const : ∀ t, L (V.const t) = 0) (le_clip : ∀ x t, L (x.clip t) ≤ L x)
    (s : ∀ x, L x = 0 → ∀ t : g.R, L (t • x) = 0)
    (h : ∀ x : V.Pt, (∀ ε, 0 < ε → ∃ y, L y = 0 ∧ x.d y ≤ ε) → L x = 0) :
    Kiln fun x => L x = 0 where
  const := zero_const
  smul := s _
  closed := h
  clip e _ := le_antisymm ((le_clip ..).trans e.le) (nonneg _)
  add {x y} hx hy := by
    rw [show x+y = (2:g.R) • x.seg y (1/2) by flat x y; cash]
    have bound := convex_L x y (t := 1/2) (by cash) (by cash)
    rw [hx, hy, mul_zero, mul_zero, add_zero] at bound
    exact s _ (le_antisymm bound (nonneg _)) _
  stack x r a lx lr la rm st j aj := by
    refine le_antisymm (rankDescent (f:=fun i => L (x i)) (r:=fun i => r i)
      la (by legal) rm (by legal) ?_ j aj) (nonneg _)
    intro i ai b
    obtain ⟨k,l,t,ak,al,u,v,p,q,e⟩ := (st i ai).resolve_left b.ne'
    have lower m (am : a m) (w : r m < r i) : g.res (r m) < g.res (r i) := by
      have : (r m : ℝˢ) + 1 ≤ r i := by standardize with w; exact_mod_cast w
      rtrop [rm i ai,rm m am]
    rw [e]
    rcases le_total (L (x l)) (L (x k)) with n|n
    · exact ⟨k,ak,lower k ak u,by cash [convex_L (x k) (x l) p q]⟩
    exact ⟨l,al,lower l al v,by cash [convex_L (x k) (x l) p q]⟩

theorem Loss.kiln (L : Loss V)
    (s : ∀ x, L x = 0 → ∀ t : g.R, L (t • x) = 0)
    (h : ∀ x : V.Pt, (∀ ε, 0 < ε → ∃ y, L y = 0 ∧ x.d y ≤ ε) → L x = 0) :
    Kiln fun x => L x = 0 :=
  Kiln.of_convex L.legal_to L.convex L.nonneg L.const L.clip s h

end Arena
end OAI.NumberTheory.RankCircuits

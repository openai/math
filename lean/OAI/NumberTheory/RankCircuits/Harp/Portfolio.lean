/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Label
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open Pool
variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X Y : z.Z.Pt}
  {a : QPack z.E I A} {c : A ⟶ᵢ ℝˢ}
  {d : QPack z.E I B} {e : B ⟶ᵢ ℝˢ}

namespace Resonates

variable {z} {r : z.Resonates g P X} {x y : ℝˢ}
  {F H : Tile → I → I → ℝˢ}

namespace Costs

open Classical IPred

variable [z.PitchEngine] [g.Small A] [HFinite A]

/-- Small legal sums of portfolios. -/
theorem sum [topS.Small A] {u : A → topS.R} {F : A → Tile → I → I → ℝˢ}
    (h : ∀ k, r.Costs (u k) (F k)) (lu : Legal u := by legal) (lf : Legal F := by legal) :
    r.Costs (Scale.sum u) (fun b i j => hsum (fun k => F k b i j)) := by
  obtain ⟨t,lt,c⟩ := r.value
  let f (s : IPred A) b i j := hsum (fun k => if k ∈ s then F k b i j else 0)
  have l : Legal f := by unfold f; legal
  have r_s (s) : r.Costs (t (f s)) (f s) := by
    refine c (f s) (by legal) ?_ ?_
    · intro b i j
      unfold f hsum hsumOn
      refine heval_mod.{0} _ (by legal) (fun k _ => ?_)
      split
      · exact (h k).bound ..
      · trop
    · intro b i j
      unfold f
      have : hcard A ≼ₐ[g.v] 1 := g.small_mod A
      focus_sum
      intro k; split
      · exact (h k).symm _ _ _
      · trop
  have e := ipred_eq_sum_thru r.ready.scope.lt_top (fun s => t (f s)) u (by
    intro s k hk
    apply (r_s (IPred.plus k s)).eq ((r_s s).add (h k))
    intro b i j
    have : f (IPred.plus k s) b i j = f s b i j + F k b i j := by
      unfold f
      rw [← one_spike k (F k b i j)]
      focus_sum
      intro n
      by_cases eq : n = k
      · subst n; simp [hk]
      · simp [eq]
    trop)
  have m := (r_s emptyP).null (fun b i j => by
    have : f emptyP b i j = 0 := by
      unfold f
      focus_sum; intro; simp
    trop)
  refine (r_s fullP).adjust (by rtrop) ?_
  intro b i j
  simp only [f,mem_fullP,↓reduceIte]
  trop

theorem sum_h {u : A → ℝˢ} {F : A → Tile → I → I → ℝˢ}
    (h : ∀ k, r.Costs (u k) (F k)) (lu : Legal u := by legal) (lf : Legal F := by legal) :
    r.Costs (hsum u) (fun b i j => hsum (fun k => F k b i j)) := by
  have l := r.ready.scope.lt_top
  have : topS.Small A := (inferInstance : g.Small A).mono l
  have m k := (h k).mod.mono l
  let f k := topS.res' (u k) (m k)
  have e k : u k =ₐ[topS.v] f k := Scale.res_approx (m k)
  refine (sum (u:=f) (fun k => (h k).atValue (by rtrop only [l,e k]))).atValue ?_
  rtrop only [l,Scale.sum_approx (by legal) e]

/-- A legal Gram certificate through g implies nonnegative energy. -/
theorem nonneg_gram (h : r.Costs x F) (v : A → Tile → I → ℝˢ)
    (e : ∀ b i j, F b i j =ₐ[g.v] hsum (fun k => v k b i * v k b j))
    (lv : Legal v := by legal) :
    0 ≤ₐ[g.v] x := by
  obtain ⟨_,_,t⟩ := r.rays (A:=A)
  obtain ⟨p,q⟩ := t v lv (fun k b i => by
    have : (v k b i)^2 ≤ hsum (fun n => v n b i * v n b i) := by
      rw [← one_spike k ((v k b i)^2)]
      focus_sum; intro n
      split
      · subst n; rw [pow_two]
      · cash
    trop only [this,e b i i,h.bound b i i])
  rtrop only [p,h.eq q e]

end Costs
end Resonates

end Archive
end OAI.NumberTheory.RankCircuits

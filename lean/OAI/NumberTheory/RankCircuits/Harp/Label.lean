/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Costs
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp.Pool

variable {E : EC.Env} {I : NSA.Obj.{0}} {P : Pool E I} {g : Scale}

theorem Ready.label (r : P.Ready g) :
    ∃ lab : (Tile → I → ℝˢ) → Query E I, Legal lab ∧
      ∀ f : Tile → I → ℝˢ, Legal f → (∀ b i, g.Mod (f b i)) →
        P.Valid g (lab f) ∧ ∀ b i, f b i =ₐ[g.v] P.shape (lab f) b i := by
  have := r.small
  obtain ⟨t,_,_,h⟩ := Legal.exists_tiny_bound (by legal)
    (fun i => (r.fine i).2.1)
  let w := hsqrt (t + (master E)⁻¹)
  have r' := r.scope
  have f : Fine E g w := by trop +zetaDelta
  have q i : 0 < P.factor w i ∧ g.Tiny (P.factor w i) := by
    trop +zetaDelta [r.fine i,h i]
  let v (x : Tile → I → ℝˢ) :=
    opack fun b => opack fun i => hfloor (x b i / P.factor w i)
  let lab x := Query.mk (v x) (basicPick E (std false)) w
  refine ⟨lab,by unfold lab v; legal,fun x lx m => ?_⟩
  have eq b i : x b i =ₐ[g.v] P.shape (lab x) b i := by
    unfold lab v
    rw [shape,Query.vec_mk,Query.rate_mk,opack_apply (A:=Tile) (by legal),
      opack_apply (A:=I) (by legal)]
    xrtrop +cash only [q i]
  exact ⟨⟨by unfold lab; rw [Query.rate_mk]; exact f,
    by unfold lab; rw [Query.test_mk]; exact priced_basic _ _,
    fun b i => by trop only [m b i,eq b i]⟩,eq⟩

end Harp.Pool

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

open Classical

theorem ray_nonneg (r : z.Resonates g P X) (v : Tile → I → ℝˢ)
    (m : ∀ b i, g.Mod (v b i)) (l : Legal v := by legal) :
    ∃ x, 0 ≤ x ∧ r.Costs x (fun b i j => v b i * v b j) := by
  obtain ⟨q,_,e⟩ := r.ready.label
  obtain ⟨a,f⟩ := e v l m
  refine ⟨(z.plunk P (q v) X).val, by rtrop only [(z.plunk P (q v)).nonneg X],
    (r.costs_plunk a).atMatrix fun b i j => ?_⟩
  exact (f b i).mul (f b j) (m _ _) (m _ _)

/-- Price arbitrary PSD grams of legal columns. -/
theorem rays (r : z.Resonates g P X) [HFinite A] [g.Small A] :
    ∃ val : (A → Tile → I → ℝˢ) → topS.R, Legal val ∧
    ∀ v, Legal v → (∀ k b i, g.Mod (v k b i)) →
      0 ≤ val v ∧ r.Costs (val v) (fun b i j => hsum (fun k => v k b i * v k b j)) := by
  obtain ⟨q,lq,e⟩ := r.ready.label
  have : topS.Small A := (inferInstance : g.Small A).mono r.ready.scope.lt_top
  refine ⟨fun v => Scale.sum (fun k => z.plunk P (q (v k)) X), by legal,
    fun v l m => ?_⟩
  have h k := e (v k) (by legal) (m k)
  have : Legal v := l
  constructor
  · focus_sum; intro; exact Loss.nonneg ..
  · refine (r.costs_plays _ (fun k => (h k).1)).atMatrix ?_
    intro b i j
    have : hcard A ≼ₐ[g.v] 1 := g.small_mod A
    focus_sum
    intro k
    exact ((h k).2 b i).mul ((h k).2 b j) (m _ _ _) (m _ _ _)

theorem one_spike [h : HFinite I] (i : I) (x : ℝˢ) :
    hsum (fun k => if k=i then x else 0) = x := by
  standardize with h; simp [FMeasure.eval_count]

/-- Legal valuation of moderate symmetric matrices (even symmetric
just through g). -/
theorem value (r : z.Resonates g P X) :
    ∃ val : (Tile → I → I → ℝˢ) → topS.R, Legal val ∧
    ∀ F, Legal F → (∀ b i j, g.Mod (F b i j)) →
      (∀ b i j, F b i j =ₐ[g.v] F b j i) → r.Costs (val F) F := by
  have := r.ready.small
  have := r.ready.small.finite
  obtain ⟨t,lt,e⟩ := r.rays (A:=I)
  let l (F : Tile → I → I → ℝˢ) (k : I) (b i) := (if k=i then 1 else 0) + F b k i
  let d (F : Tile → I → I → ℝˢ) (k : I) (b i) := (if k=i then 1 else 0) - F b k i
  have ll : Legal l := by unfold l; legal
  have ld : Legal d := by unfold d; legal
  refine ⟨fun F => 4⁻¹ * (t (l F) - t (d F)),by legal,
    fun F lf m s => ?_⟩
  have : Legal F := lf
  have el := e (l F) (by legal) (fun k b i => by unfold l; split <;> trop only [m b k i])
  have ed := e (d F) (by legal) (fun k b i => by unfold d; split <;> trop only [m b k i])
  refine ((el.2.sub ed.2).scale 4⁻¹).adjust (by rtrop) ?_
  intro b i j
  have u :
      hsum (fun k => l F k b i * l F k b j) - hsum (fun k => d F k b i * d F k b j) =
        2 * F b i j + 2 * F b j i := by
    rw [← one_spike i (2 * F b i j),← one_spike j (2 * F b j i)]
    focus_sum
    intro k
    unfold l d; split_ifs <;> subst_vars <;> ring
  rw [u]
  trop +ring only [s b i j]

end Resonates

end Archive
end OAI.NumberTheory.RankCircuits

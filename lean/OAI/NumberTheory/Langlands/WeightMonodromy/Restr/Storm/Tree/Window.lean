module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Tree.Retention
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Collision
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

/-!
# Loss in an actual window, from the contact tree

Apply the abstract result to the lifted window, translating to floor zero
in its ambient room.
-/

namespace Tree

open Packet Chamber

section

variable {G X : Type} [Lattice X] [OrderBot X] (J : Stack G → X)

def twigs (U : Stack G) := U.labels.sup (fun a => J (twig U a))

private theorem one (U : Stack G) (a) (ha : U.labels = {a}) : twigs J U = J U := by
  rw [twigs, ha, Finset.sup_singleton]
  simp [twig, ← ha]

private theorem fork {P : PhaseData G} {U V W : Stack G} {c}
    (s : U.Split P c V W) :
    twigs J U = twigs J V ⊔ twigs J W := by
  classical
  unfold twigs twig
  rw [Stack.labels_union s, Finset.sup_union, s.left.r, s.left.l, s.right.r, s.right.l]

variable [Ranked X]

def Result (P : PhaseData G) (U : Stack G) (w h : ℝ) : Prop :=
  twigs J U ≤ J U ∧
  rk (J U) = U.total w * (U.r - U.l) * h ∧
  ∑ a ∈ U.labels, rk (J (twig U a)) = rk (J U) ∧
  rk (J U) - rk (twigs J U) ≤ bill P U w ∧
  (Deep P U w h 0 → rk (J U) - rk (twigs J U) = bill P U w)

private theorem transfer {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
    {P : PhaseData G} {U : Stack G} {w h : ℝ}
    {o : Y} {z : Stack G → ℝ → Y}
    (vp : P.Valid) (hu : P.Ultrametric) (hw : 0 ≤ w) (vu : U.Valid P P.L)
    (e : X → Y)
    (le : ∀ a b, e a ≤ e b → a ≤ b)
    (join : ∀ a b, e (a ⊔ b) = e a ⊔ e b)
    (ar : ∀ a, area o (e a) = rk a)
    (law : Split.Law P (U.total w) w h o (fun V => e (J V)) z) :
    Result J P U w h := by
  have k := loss_tree law hw vp hu (I := fun V => e (twigs J V))
    (fun _ _ eq => congrArg _ (one _ _ _ eq))
    (fun s => (congrArg e (fork J s)).trans (join ..)) vu le_rfl
  have size : rk (J U) = U.total w * (U.r - U.l) * h :=
    (ar _).symm.trans ((law.size vu le_rfl).trans (mul_comm ..))
  refine ⟨le _ _ k.le, size, ?_, ?_, ?_⟩
  · rw [size]
    calc
      _ = ∑ _ ∈ U.labels, h * (w * (U.r - U.l)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have sub : U.Sub (twig U a) := ⟨rfl, rfl, Finset.singleton_subset_iff.mpr ha⟩
        rw [← ar, law.size (vu.sub sub (Finset.singleton_nonempty _)) (sub_mass hw sub)]
        simp [twig, Stack.total, Stack.card]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Stack.total, Stack.card]
        ring
  · rw [← ar, ← ar]
    exact k.bound
  · intro dp
    rw [← ar, ← ar]
    exact (k.deep dp).1

end

open Thick

theorem window {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
    {A : Source s Ω D} (C : Chart A) (v : FinPlace P) (ν : Digits)
    (U : Stack K.G) (w l u : ℝ) (hw : 0 ≤ w)
    (vp : (r.phase v).Valid) (hu : (r.phase v).Ultrametric) (vu : U.Valid (r.phase v) (r.phase v).L)
    (law : ∃ z, Split.Law (r.phase v) (U.total w) w (u-l) 0
      (fun V => (C.prism ν v).strip 0 (u-l) (C.mark ν (V.band.profile w))) z) :
    Result (fun V => jet C v ν V.band w l u) (r.phase v) U w (u-l) := by
  obtain ⟨z, law⟩ := law
  let Q := A.rooms v (C.row ν)
  refine transfer _ vp hu hw vu (o := 0) (z := z)
    (fun a => shift (Q.lift a) (-l)) ?_ ?_ ?_ ?_
  · intro a b h
    exact Q.lift_le.mp (shift_le_shift_iff.mp h)
  · intro a b
    rw [Q.lift_sup, shift_sup]
  · intro a
    rw [area, rk_shift, Q.mass, Q.rk_lift, Q.rk_zero]
    ring
  · simp only [jet, ← Q.prism_strip, Q.prism.shift_strip, add_neg_cancel, ← sub_eq_add_neg]
    exact law

end Tree
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

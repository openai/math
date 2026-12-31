module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelTail

/-!
# Cuts resolved at one price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false
open scoped Ac

namespace Aux
lemma via {α β : Type*} [Lattice α] [Lattice β] [Ranked α] [Ranked β]
    (f : α → β) (m : Monotone f) (t : ℝ) (e : ∀ x, rk (f x) = t * rk x) (x y) :
    gap (f x) (f y) ≤ t * gap x y := by
  rw [gap, gap, mul_sub, e _, ← e (x ⊓ y)]
  exact sub_le_sub le_rfl (rk_mono (le_inf (m inf_le_left) (m inf_le_right)))
end Aux

lemma gap_tail {C : Ac} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [GenericKit] {A : FB C} {W h} (hh : 0 ≤ h) (hw : h ≤ W) (x y : Sb (gen C A)) :
    gap (genTail W h x) (genTail W h y) ≤ h * gap x y :=
  Aux.via _ (genTail_mono W h) _ (fun _ => (rk_genTail_of_le hw _).trans
    (congrArg (· * _) (max_eq_left hh))) x y
open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

namespace Jewelry

variable {X : Role U r} {b : Audio f C P v} {s : Tint} {o : X.Pearls f s}
  (g : X.Jewelry b s o)

def peel (h : ℝ) (i) (x : X.sites i) : Sb ((X.aerial b).bus v i) :=
  genTail (v.W i) (v.width i * h) (g.cap i x)

variable {h ε : ℝ}

lemma fee (hh : 0 ≤ h) (n) (he : 1 < ε) :
    ∀ᶠ i in U.f, ∀ x : X.sites i, x.Tier n →
      AtRate (v.width i * h) (ε * X.cash b s i) (g.peel h i x) := by
  filter_upwards [v.wide h, g.cost n (sub_pos.mpr he)] with i w e x hx
  refine (tail_atRate (mul_nonneg (v.width_pos i).le hh) w le_rfl
    (g.cap i x)).mono le_rfl ?_
  have t : rk (g.cap i x) - X.cash b s i ≤ (ε-1) * X.cash b s i :=
    (le_abs_self _).trans (e x hx)
  linarith only [t]

lemma holds (hh : 0 < h) (n) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x : X.sites i, x.Tier n →
      ∀ d : Badge → Offset S.n F,
      (∀ a ∈ X.A, d a ∈ (S.chartAt (r.x a).style).cube ((r.x a).rim (r.micro i a))) →
        gap ((X.play b s).item v i {x with offset := d} h)
            (g.peel h i x) ≤ ε * (v.width i * (X.play b s).mass i) := by
  filter_upwards [v.wide h, g.cover n (div_pos he hh)] with i w e x hx d hr
  have pos := (mul_pos (v.width_pos i) hh).le
  refine (gap_tail pos w _ _).trans
    ((mul_le_mul_of_nonneg_left (e x hx d hr) pos).trans_eq ?_)
  field_simp

lemma docks (hh : 0 ≤ h) (m n) :
    ∀ᶠ i in U.f, ∀ x : X.sites i, x.Tier n →
      gap (g.peel h i x)
        ((o.dots m i).sup fun d => (X.play b s).item v i {x with offset := d} h) ≤
        v.width i * ((m+1:ℝ)⁻¹*h * X.cash b s i) := by
  filter_upwards [v.wide h, g.land m n] with i hw hi x hx
  refine (hi x hx _ _ ⟨mul_nonneg (v.width_pos i).le hh, hw⟩).trans_eq ?_
  change _ * X.cash b s i = _
  ring

end Jewelry

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

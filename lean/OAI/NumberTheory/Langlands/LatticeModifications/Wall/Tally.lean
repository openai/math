module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScaleFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Translate

/-!
# The chamber measurement on step-weighted marked homology

Our primary target is finite recipes with refinement laws.
Here is their algebraic content, integrating all coupons and
all finite-request identities within a chamber.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands

open AG AG.Space Ordnance Plaques Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}

lemma AfterFine.step_ext {D : Setting R} {P} (e : AfterFine D P)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : D.plaques.simple →ₗ[ℂ] M}
    (t : ∀ ⦃V⦄, IsCO V → ∀ ⦃c⦄, P V c →
      ∀ (h : c ∈ D.plaques.small), f (D.plaques.bit h) = g (D.plaques.bit h)) :
    f = g :=
  LinearMap.ext (e.step _ (by simp)
    (fun x y a b => by rw [map_add,map_add,a,b])
    (fun _ _ a => by rw [map_smul,map_smul,a]) t)

lemma Ordnance.Offer.Valid.test_unique {w : A.Offer σ} {b : A.ChartBook σ}
    (v : w.Valid b) {V c} (h : w.CanTest V c) (δ) :
    (w.test δ c).book.Unique :=
  v.unique δ (h.2.pay v.patrol v.co h.1)

abbrev Setting.stepRep (D : Setting R) := D.plaques.coinsRep.comp R.wtDiag

namespace WT
variable [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}


abbrev Tally (A : Ordnance S) (d : Dial S σ) (i : R.I) :=
  MarkCH A.D.stepRep (S.profile i).word →ₗ[ℂ] (A.alcove d).Prices

namespace Chamber

variable (H : Chamber A d i j e p)
include H

lemma fine {x : Input S i a} {w} (h : p x w) : AfterFine A.D w.CanTest := by
  have e := H.mix x x x 0 (.inl (by simp)) h h h
  exact ⟨e.valid,e.portrait,e.event.mono fun _ i => i.1⟩

variable (g : (A.alcove d).Scaffold)
include g

lemma fare_relation (x y z : Input S i a) (q : ℚ)
    (h : Negligible j e (x - (y + q • z)))
    {u v w} (hx : p x u) (hy : p y v) (hz : p z w) :
    u.fare (A.alcove d) = v.fare (A.alcove d) + (q : ℂ) • w.fare (A.alcove d) := by
  have X := H.valid _ _ hx
  have Y := H.valid _ _ hy
  have Z := H.valid _ _ hz
  apply (H.mix _ _ _ q h hx hy hz).step_ext
  rintro V co c ⟨uc,vc,wc,m⟩ hs
  let s := u.sectors ∪ v.sectors ∪ w.sectors
  rw [LinearMap.add_apply, LinearMap.smul_apply,
    X.fare_bit (H.fine hx) g co uc (s := s)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    Y.fare_bit (H.fine hy) g co vc (s := s)
      (Finset.subset_union_right.trans Finset.subset_union_left),
    Z.fare_bit (H.fine hz) g co wc (s := s) Finset.subset_union_right,
    smul_comm (q : ℂ), ← smul_add, Finset.smul_sum (r := (q : ℂ)), ← Finset.sum_add_distrib]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun δ _ =>
    (m δ).ask g (X.test_unique uc _) (Y.test_unique vc _) (Z.test_unique wc _))

lemma fare_translate (x : Input S i a) (j : R.J) {b} (h : j.Allows a b)
    {u v} (hx : p x u) (hy : p (x.post (bounded.translate _ h) rfl) v) (z) :
    v.fare (A.alcove d) (A.D.stepRep j z) = u.fare (A.alcove d) z := by
  have X := H.valid _ _ hx
  have Y := H.valid _ _ hy
  obtain ⟨t,E⟩ := H.translate x j h hx hy
  let a := R.wtDiag j
  have := E.valid
  have e : (u.fare (A.alcove d)).comp (A.D.plaques.coinsRep a⁻¹) = v.fare (A.alcove d) := by
    apply E.step_ext
    rintro V co c ⟨uc,vc,m⟩ hs
    let s := u.sectors ∪ v.sectors.image (· - t)
    have sub : v.sectors ⊆ s.image (· + t) := fun δ i =>
      Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i),
        sub_add_cancel δ t⟩
    rw [LinearMap.comp_apply, coinsRep_bit,
      Y.fare_bit (H.fine hy) g co vc sub,
      Finset.sum_image (add_left_injective t).injOn]
    erw [X.fare_bit (H.fine hx) g (oldLevel_co a co) uc (s := s) Finset.subset_union_left,
      oldLevel_vol]
    exact congrArg (_ • ·) (Finset.sum_congr rfl fun δ _ =>
      (m δ).ask g (X.test_unique uc _) (Y.test_unique vc _))
  rw [← e]
  change u.fare _ (A.D.plaques.coinsRep a⁻¹ (A.D.plaques.coinsRep a z)) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

omit g in
private def burden (x : Input S i a) := (H.supply x).choose.fare (A.alcove d)

private lemma burden_eq (x : Input S i a) {w} (h : p x w) :
    H.burden x = w.fare (A.alcove d) := by
  have e := H.fare_relation g x x x 0 (.inl (by simp)) (H.supply x).choose_spec.1 h h
  rw [Rat.cast_zero, zero_smul, add_zero] at e; exact e

private lemma burden_relation (x y z : Input S i a)
    (h : Negligible j e (x - (y + z))) :
    H.burden x = H.burden y + H.burden z := by
  have r := H.fare_relation g x y z 1 (by rwa [one_smul]) (H.supply x).choose_spec.1
    (H.supply y).choose_spec.1 (H.supply z).choose_spec.1
  rw [Rat.cast_one, one_smul] at r
  exact r

private lemma burden_zero : H.burden (0 : Input S i a) = 0 :=
  left_eq_add.mp (H.burden_relation g 0 0 0 (.inl (by simp)))

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]

private def fares : MarkCH.Family A.D.stepRep (S.profile i).word (A.alcove d).Prices where
  app a :=
    { toFun := H.burden
      map_zero' := H.burden_zero g
      map_add' := fun _ _ => H.burden_relation g _ _ _ (.inl (by simp)) }
  translate h x z := H.fare_translate g x _ h
    (H.supply x).choose_spec.1 (H.supply _).choose_spec.1 z
  expand := by
    intro a b h x
    refine LinearMap.ext fun z => ?_
    have r := H.fare_translate g x 1 (J.allows_one h)
      (H.supply x).choose_spec.1 (H.supply _).choose_spec.1 z
    rw [bounded.translate_one, map_one, Module.End.one_apply] at r
    exact r

end Chamber

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]

/-- Universal property of the measurement on step-weighted marked homology.
Every chamber recipe for any marked input computes it. -/
def Tallies (p : Prescription A σ i) (F : Tally A d i) : Prop :=
  ∀ ⦃a⦄ (x : Input S i a) ⦃w⦄, p x w → ∀ z,
    F (MarkCH.inject A.D.stepRep x z) = w.fare (A.alcove d) z

/-- The finite-refinement measurement, via its universal property. -/
def tally (d : Dial S σ) (p : Prescription A σ i) : Tally A d i :=
  Classical.epsilon (Tallies p)

namespace Chamber

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (H : Chamber A d i j e p) (g : (A.alcove d).Scaffold)
include H g

theorem tallies : Tallies p (tally d p) :=
  Classical.epsilon_spec (p := Tallies p) ⟨(H.fares g).lift, fun _ x _ h z =>
    ((H.fares g).lift_inject x z).trans (DFunLike.congr_fun (H.burden_eq g x h) z)⟩

theorem tally_unique {F : Tally A d i} (h : Tallies p F) : F = tally d p :=
  MarkCH.inject_ext _ fun _ x z =>
    let ⟨_,w,_⟩ := H.supply x
    (h x w z).trans (H.tallies g x w z).symm

theorem tally_vanish {x : Input S i a} (h : Negligible j e x) (z) :
    tally d p (MarkCH.inject A.D.stepRep x z) = 0 := by
  rw [H.tallies g x (H.supply x).choose_spec.1]
  change H.burden x z = _
  rw [H.burden_relation g x 0 0 (by simpa using h), H.burden_zero g, add_zero]
  rfl

theorem tally_grade {n : ℤ} (hne : n ≠ (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j) :
    MarkCH.grade A.D.stepRep (S.profile i).word n ≤ LinearMap.ker (tally d p) :=
  MarkCH.grade_le_inject _ fun _ _ z hx =>
    H.tally_vanish g (.inr (.inl ⟨-n, by omega, hx⟩)) z

theorem tally_high (u) (h : (S.profile i).dim u < e u) : tally d p = 0 :=
  MarkCH.inject_ext _ fun _ _ z => H.tally_vanish g (.inr (.inr ⟨u,h⟩)) z

end Chamber
end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

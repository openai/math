module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger.HueBlend

/-!
# Light after a slide
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

open CategoryTheory.Langlands


set_option autoImplicit false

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

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

variable {L : Reed X b a N D n} {δ : ℝ} (M : L.Ledger δ)

variable (z : ∀ i, Pass N i → ℝ)

/-- Lamp tag at a shifted height. -/
def fiber (t : ℝ) (g : D.Key) : X.Tag b N :=
  fun i m => crop (v.width i * D.H) (dunk (z i m) (M.flame t g i m))

lemma staysFiber (t g) : Stays D.H n (M.fiber z t g) :=
  Eventually.of_forall fun _ _ _ => crop_killed ..

lemma high (t) (g : D.Key) :
    Earns L.play (hot a t g.val) D.P n (strip r v a D.pay) (M.fiber z t g) := by
  refine Earns.via ((M.staysFiber ..).above D.HP) (M.stays t g) ?_ (M.earns t g)
  intro ε he
  exact .of_forall fun i _ _ =>
    (gap_nonpos.mpr ((crop_le ..).trans (dunk_le ..))).trans
      (mul_nonneg he.le (mul_nonneg (v.width_pos i).le (buck_pos ..).le))

lemma nearFiber (t g) :
    Nearer n (M.fiber z t g) ((L.stone t).rub D.H) := by
  intro ε he
  filter_upwards [M.near t g ε he, v.wide D.P] with i h wide m hm
  have hp := (v.width_pos i).le
  have crop : crop (v.width i * D.H) (L.foot t i m) =
      (L.stone t).rub D.H i m :=
    crop_gen wide (mul_nonneg hp D.Hpos.le) (mul_le_mul_of_nonneg_left D.HP hp) _
  rw [← crop]
  exact (crop_gap ..).trans ((gap_mono_left (dunk_le ..) _).trans (h m hm))

lemma low (t g) :
    Earns L.play (cheap a t) D.H n (strip r v a D.pay) (M.fiber z t g) :=
  Earns.via (M.staysFiber ..) ((L.gem t).rate L.play _ D.Hpos.le _).stays
    (M.nearFiber z t g)
    ((L.gem t).earns _ D.Hpos.le _ _)

variable (hz : On N U n fun i m =>
  z i m ∈ Set.Icc 0 (v.width i * D.P - v.width i * D.E))
include hz

lemma core (t) :
    On N U n fun i m =>
      (L.stone t).rub D.H i m ≤ M.fiber z t D.keys.root i m := by
  filter_upwards [hz, v.wide D.P] with i hz wide m hm
  have hp := (v.width_pos i).le
  obtain ⟨zp, zu⟩ := hz m hm
  have lower : v.width i * D.H ≤ v.width i * D.P - z i m :=
    (mul_le_mul_of_nonneg_left D.HE hp).trans (by linarith)
  refine le_trans ?_ (crop_mono _ (dunk_mono _ (M.root ..)))
  change _ ≤ crop _ (dunk (z i m) (genTail _ _ ((L.stone t).stone i m)))
  rw [dunk_gen wide zp, crop_gen ((sub_le_self _ zp).trans wide)
    (mul_nonneg hp D.Hpos.le) lower]
  exact le_rfl

lemma lamps {t} (ht : t ∈ D.launches) (g : D.Key) (gp : 0 < g.1) :
    Lamps L.play a (hot a t g) D.H D.E n (strip r v a (D.far g)) (M.fiber z t g) δ := by
  unfold Lamps
  filter_upwards [M.tight, v.wide D.P, hz] with i tight wide hz m hm
  let lag := v.width i * D.P - v.width i * D.E
  obtain ⟨zp, zu⟩ := hz m hm
  have pos : 0 ≤ lag := zp.trans zu
  have ep := mul_nonneg (v.width_pos i).le D.Epos.le
  refine ⟨crop (v.width i * D.E) (dunk lag (M.flame t g i m)), crop_killed ..,
    crop_mono _ ((crop_le ..).trans (dunk_anti zp zu _)), ?_⟩
  intro x hx d hd
  have site : Cube r X.A i d := by
    rw [L.atom]
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact hd.2
  let p : L.Mark m := ⟨g, gp, x, hx, d, site⟩
  have hm := tight m hm t ht p
  have slide : crop (v.width i * D.E) (dunk lag (p.item t)) =
      X.bead b L.play (hot a t g) D.E m x d := by
    let c := (X.play b (hot a t g)).cut i (m.sock L.play x d)
    change crop _ (dunk lag (genTail _ _ c)) = genTail _ _ c
    rw [dunk_gen wide pos, show v.width i * D.P - lag = _ from sub_sub_cancel ..,
      crop_gen ((mul_le_mul_of_nonneg_left D.EP (v.width_pos i).le).trans wide) ep le_rfl]
  rw [← slide]
  exact (crop_gap ..).trans ((dunk_gap ..).trans ((gap_anti_right le_sup_left _).trans hm))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

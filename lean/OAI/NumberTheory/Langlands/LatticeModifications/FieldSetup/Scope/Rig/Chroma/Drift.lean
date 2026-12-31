module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Axis

/-!
# Transport through prefixes of a block
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

def Drift (t : ℝ) (d : Bool) (x y : S.MG (WR p)) : Prop :=
  ∃ r : (std S.n d).Strip S.Emb (WI p),
    Congr (dep p t) x (y * Gauge.map (embed p) r.u)

namespace Drift

variable {t : ℝ} {d : Bool} {x y : S.MG (WR p)}

lemma close : Drift t d x y →
    Coset.Close (dep p t) (Coset.mk (WI p) x) (Coset.mk (WI p) y)
  | ⟨r,h⟩ => (Coset.close_mk.mpr ⟨r.u, h.symm⟩).symm

lemma under (m : Cochar S.n S.Emb)
    (he : ∀ (r : (std S.n d).Root) e, m e r.j ≤ m e r.i)
    (i : Bool) (h : Drift t d x y) :
    Drift t d (x * (strike p m (c.beat i))⁻¹) (y * (strike p m (c.beat i))⁻¹) := by
  obtain ⟨r,h⟩ := h
  let w : (std S.n d).Strip S.Emb (WI p) := fun k e =>
    c.hammerhead i ^ (m e k.i - m e k.j).toNat * r k e
  let s := strike p m (c.beat i)
  have E : s * Gauge.map (embed p) r.u = Gauge.map (embed p) w.u * s := by
    apply Strip.dg_mul_u_map
    intro k e
    dsimp only [w,powv]
    rw [map_mul,map_pow, ← beat_val, div_eq_mul_inv, ← zpow_sub, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (he k e))]

  refine ⟨w,?_⟩
  change Congr _ (x * s⁻¹) (y * s⁻¹ * _)
  have J : s⁻¹ * Gauge.map (embed p) w.u = Gauge.map (embed p) r.u * s⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, E, mul_inv_cancel_right]
  rw [mul_assoc,J, ← mul_assoc]
  exact h.mul (.refl ..)

lemma backward {k} (e : a.block k = d)
    (h : Drift t d (x * a.pr c.drum.z d k.succ) (y * a.pr c.drum.z d k.succ)) :
    Drift t d (x * a.pr c.drum.z d k.castSucc) (y * a.pr c.drum.z d k.castSucc) := by
  rw [a.pr_succ _ e,c.tags_beat d k e, ← mul_assoc, ← mul_assoc] at h
  have mono := Bands.eta_root (a.step k) d (a.rank k)
  have z := h.under c _ mono d
  change Drift t d (_ * _ * ((a.step k).chord d _)⁻¹) (_ * _ * ((a.step k).chord d _)⁻¹) at z
  rwa [mul_inv_cancel_right,mul_inv_cancel_right] at z

lemma through
    (h : Drift t d (x * a.pr c.drum.z d (a.hi d)) (y * a.pr c.drum.z d (a.hi d)))
    {v} (hv : a.On d v) :
    Drift t d (x * a.pr c.drum.z d v) (y * a.pr c.drum.z d v) :=
  a.block_rev (P:=fun v => Drift t d (x * a.pr c.drum.z d v) (y * a.pr c.drum.z d v))
    h (fun _ e ih => ih.backward c e) hv


lemma across (h : Drift t d x y) (v) :
    Drift t d (x * a.pr c.drum.z (!d) v) (y * a.pr c.drum.z (!d) v) := by
  rw [c.prefix_eq]
  have mono (r : (std S.n d).Root) (e) :
      (-a.weight (!d) v) e r.j ≤ (-a.weight (!d) v) e r.i := by
    apply neg_le_neg
    have sw : (std S.n (!d)).wt r.i < (std S.n (!d)).wt r.j := by
      cases d
      · exact neg_lt_neg_iff.mp r.prop
      · exact neg_lt_neg r.prop
    exact a.weight_mono _ v e ⟨(r.j,r.i),sw⟩
  have z := h.under c _ mono (!d)
  rwa [strike_neg,map_inv,inv_inv] at z

lemma hop (h : Drift t d x y) (ht : 0 < t) (i) :
    Drift t d (a.hopF c.drum i x) (a.hopF c.drum i y) := by
  cases i
  · exact h
  obtain ⟨r,h⟩ := h
  have k := (a.depthOK c.z).F_congr ht h
  rw [map_mul,Tags.F_map,Tags.FA,Strip.u_shift] at k
  exact ⟨_,k.mono (Tags.depth_antitone ((le_mul_iff_one_le_left ht).mpr loud.le))⟩

end Drift

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

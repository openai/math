module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Groove
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
Choosing an acorn ray with a high corner.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

open Flight Lab

/-- A cofinal set of potential corners on the heading data. -/
def Altitude {D ι : Type} (Y : Face) (h : Heading D ι) (p : Qty → D → Prop) : Prop :=
  ∀ z, ∃ w d, Sunny Y w ∧ h.pos w d ∧ p w d ∧ h.cone.Pos (qr (h.label w d) - z)

namespace Altitude
omit [Serre.Available]
variable {D ι : Type} [AddCommGroup D] {h : Heading D ι} (v : h.Valid Y)

private lemma common_q (L : Lab ι) (y z) :
    ∃ a, L.Pos (qr a) ∧ L.Pos (qr a - y) ∧ L.Pos (qr a - z) := by
  obtain ⟨d, hd⟩ := L.exists_qpos
  have f := (L.ray_eventually_above hd y).and (L.ray_eventually_above hd z)
  obtain ⟨n, hn, p⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually f)).exists
  refine ⟨n • d, ?_⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  exact ⟨L.smul (by exact_mod_cast hn) hd, p⟩

include v

private lemma sunny_of {w s : Qty} (hs : Sunny Y s) (hw : Y.supports w) {d}
    (p : h.cone.Pos (qr (h.label w d) - qr (h.label s 0))) : Sunny Y w := by
  refine ⟨hw, fun i hi => ?_⟩
  have pw : h.pos (w - s) d := by
    unfold Heading.pos
    rw [← add_sub_cancel_right (qr _) (qr (h.label s 0)), ← map_add, ← v.label_add, sub_add_cancel, add_zero]
    exact p
  have q := (v.bright (v.live_of_pos (hw.sub hs.1) pw)).1
  exact lt_of_lt_of_le (hs.2 _ hi) (sub_nonneg.mp (q.2 i))

/-- Tail criterion for altitude. -/
theorem of_tail {p : Qty → D → Prop} (c)
    (yes : ∀ w d, Sunny Y w → h.pos w d → h.cone.Pos (qr (h.label w d) - c) → p w d) :
    Altitude Y h p := by
  classical
  intro z
  obtain ⟨b, _, zc, zz⟩ := common_q h.cone c z
  let s : Qty := fun i => if i ∈ Y then 1 else 0
  have hs : Sunny Y s := ⟨fun i hi => ite_eq_right hi, fun i hi => by simp [s, hi]⟩
  obtain ⟨a, p, q, r⟩ := common_q h.cone (qr (h.label s 0)) (qr b)
  obtain ⟨w, d, hw, rfl⟩ := v.surj a
  have t := sunny_of v hs hw q
  exact ⟨w, d, t, p, yes _ _ t p (by simpa using h.cone.add r zc), by simpa using h.cone.add r zz⟩

theorem full {p : Qty → D → Prop} (yes : ∀ w d, Sunny Y w → h.pos w d → p w d) :
    Altitude Y h p :=
  of_tail v 0 fun w d s t _ => yes w d s t

end Altitude

namespace Payee
variable {g : Payee x U m Y} (s : Staffed x U m Y) (v : g.head.Valid Y)

include s v in
private lemma through (j : g.Acorn) (d) :
    ∃ f : Step → g.Acorn, f 0 = j ∧ ∀ t, (f t).lab = j.lab + t () • d := by
  classical
  have (t : Step) : ∃ k : g.Acorn, k.lab = j.lab + t () • d ∧ (t = 0 → k = j) := by
    by_cases h : t = 0
    · exact ⟨j, by simp [h], fun _ => rfl⟩
    obtain ⟨w, e, hw, u⟩ := v.surj (j.lab + t () • d)
    obtain ⟨k, hk, rfl⟩ := g.exists_acorn s hw e
    subst w
    exact ⟨k, u, fun p => (h p).elim⟩
  choose f lab h using this
  exact ⟨f, h 0 rfl, lab⟩

include s in
theorem acorn_total (a : g.Seed) {w} (hw : Y.supports w) (d : g.D) :
    ∃ j : g.Acorn, j.width a = w ∧ j.fee a = d := by
  obtain ⟨j, p, q⟩ := g.exists_acorn s (hw.sub a.1.property.width.supports) (d - a.2)
  exact ⟨j, (congrArg (_+·) p).trans (add_sub_cancel ..), (congrArg (_+·) q).trans (add_sub_cancel ..)⟩

include s v in
/-- Acorn ray on the tail (in fact from t > -2) with a corner of prescribed type. -/
theorem skyline {p} (alt : Altitude Y g.head p) (a : g.Seed) {eligible}
    (tail : g.studio.test.Tail eligible) :
    ∃ j : Step → g.Acorn, Groove j ∧ (j 0).Pos a ∧ Sunny Y ((j 0).width a) ∧
      p ((j 0).width a) ((j 0).fee a) ∧ ∀ t, -2 < t () → eligible (j t).packet := by
  obtain ⟨z, h⟩ := tail
  obtain ⟨d, hd⟩ := g.head.cone.exists_qpos
  let c := qr (g.head.label (g.grain a).width a.2)
  obtain ⟨w, e, sun, pos, yes, high⟩ := alt (c + z + (2 : ℝ) • qr d)
  obtain ⟨j, rfl, rfl⟩ := acorn_total s a sun.1 e
  obtain ⟨f, rfl, r⟩ := through s v j d
  refine ⟨f, ⟨d, hd, r⟩, pos, sun, yes, fun t ht => h _ ?_⟩
  rw [Acorn.label_packet]
  change g.head.cone.Pos (qr (f t).lab - z)
  rw [r, map_add, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  have l : 0 < (t () : ℝ) + 2 := by exact_mod_cast neg_lt_iff_pos_add.mp ht
  have k := g.head.cone.add high (g.head.cone.smul l hd)
  change g.head.cone.Pos (qr (g.head.label (_ + _) (_ + _)) - _ + _) at k
  rw [v.label_add, map_add, add_smul] at k
  convert k using 1
  change _ = c + qr (f 0).lab - _ + _
  abel

end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications

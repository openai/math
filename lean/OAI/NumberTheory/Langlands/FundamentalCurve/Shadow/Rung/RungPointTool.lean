module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungQWatch
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.ObsTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SquareRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Tangent and tensor rules at level points
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

variable [Stations L]
variable (p : L.Pt)
variable {V : B.R.NG} {u : Mor (W L X).gen (W L Y).gen}

private theorem block {g : Mor (W L Z).gen (W L V).gen}
    (hu : (W L X).Rat (W L Y) u) (hg : (W L Z).Rat (W L V) g) :
    let h := L.liftArrow u ⊗ₐ L.liftArrow g
    ((s L).StrictAt p h ↔
      ((W L X).tensor (W L Z)).StrictAt ((W L Y).tensor (W L V)) p (u ⊗ₐ g)) ∧
    ((s L).q p 0 h =
      ((W L X).tensor (W L Z)).obsRank ((W L Y).tensor (W L V)) p (u ⊗ₐ g)) := by
  rw [← L.liftArrow_tensor]
  have ht := rat_tensor ((rat_lift L _).mpr hu) ((rat_lift L _).mpr hg)
  rw [← L.liftArrow_tensor,rat_lift] at ht
  dsimp only
  rw [strictAt_lift,obs_zero _ _ ht]
  let a := L.wireMul X Z
  let b := L.wireMul Y V
  obtain ⟨k,r⟩ := (hu.tensor hg).square_obs ht (L.H.obj.iso a) (L.H.obj.iso b)
    ((L.H.gen.iso a).hom_inv_seq _) p p.toPoint.iso
  exact ⟨⟨fun h => ⟨hu.tensor hg,k.symm.trans h.eq⟩, fun h => ⟨ht,k.trans h.eq⟩⟩,r⟩

variable {L p}

theorem product_point {g : Mor Z V} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) :
    (s L).StrictAt p (f ⊗ₐ g) ∧
    (s L).q p 0 (f ⊗ₐ g) = (s L).q p 0 f * (s L).q p 0 g := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  obtain ⟨a,b⟩ := block L p h.rat k.rat
  rw [a,b,obs_zero _ _ h.rat,obs_zero _ _ k.rat]
  exact ⟨p.toPoint.spectator.strict_tensor p.toPoint.read h k,p.toPoint.obs_tensor h k⟩


theorem wr_point (p : L.Pt) (hf : (s L).rat f) (Z : B.R.NG) :
    (∀ _ : 0 < room L Z, (s L).StrictAt p (f ▷ₐ Z) ↔ (s L).StrictAt p f) ∧
    (s L).q p 0 (f ▷ₐ Z) = (s L).q p 0 f * room L Z := by
  obtain ⟨u,h,rfl⟩ := hf
  have i := (rat_lift L _).mp (show (s L).rat (L.liftArrow (aid (W L Z).gen))
    by rw [L.liftArrow_aid]; exact (clear_id L Z).rat)
  obtain ⟨a,b⟩ := block L p h i
  rw [L.liftArrow_aid] at a b
  have v := p.toPoint.spectator
  have r := p.toPoint.read
  have d := v.defect_wr r h (W L Z)
  rw [← (W L Z).rank_eq_rk,wire_space] at d
  rw [a,b,strictAt_lift]
  constructor
  · intro hz
    refine ⟨fun k => ⟨h,?_⟩,fun k => v.strict_wr r k _⟩
    exact (mul_eq_zero.mp (d.symm.trans k.eq)).resolve_right hz.ne'
  · rw [v.obsRank_wr r h,← (W L Z).rank_eq_rk,wire_space,obs_zero L p h]


section

variable (L p)

private abbrev tan (u : Mor (W L X).gen (W L Y).gen) :=
  p.toPoint.tan (W L X) (W L Y) u

variable {L p}

private theorem read_tan (h : (W L X).StrictAt (W L Y) p u) :
    p.toPoint.rep.watch.F.map (tan L p u) =
      p.toPoint.rep.watch.sp (W L X) (W L Y) u :=
  p.toPoint.map_tan (L.wire_neutral X) (L.wire_neutral Y)
    (Stations.clear p X Y) h

theorem tan_add {g : Mor X Y} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) :
    (s L).tan p (f+g) = (s L).tan p f + (s L).tan p g := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  have z : tan L p (u+v) = tan L p u + tan L p v := by
    apply p.toPoint.faithful_neutral (L.wire_neutral X) (L.wire_neutral Y)
    dsimp only
    rw [read_tan (h.add p.toPoint.probe k),AF.map_add,read_tan h,read_tan k]
    exact p.toPoint.rep.watch.sp_add (p.toPoint.watch_strict h) (p.toPoint.watch_strict k)
  unfold tan at z
  rw [← L.liftArrow_add,lift_tan,lift_tan,lift_tan,z,Bundle.map_add,L.liftArrow_add]


theorem tan_seq {g : Mor Y Z} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) :
    (s L).tan p (f ≫ₐ g) = (s L).tan p f ≫ₐ (s L).tan p g := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  have z : tan L p (u ≫ₐ v) = tan L p u ≫ₐ tan L p v := by
    apply p.toPoint.faithful_neutral (L.wire_neutral X) (L.wire_neutral Z)
    dsimp only
    rw [read_tan (h.seq p.toPoint.probe k),AF.map_seq,read_tan h,read_tan k]
    exact p.toPoint.rep.watch.sp_seq (p.toPoint.watch_strict h) (p.toPoint.watch_strict k)
  unfold tan at z
  rw [← L.liftArrow_seq,lift_tan,lift_tan,lift_tan,z,Bundle.map_seq _ (W L Y),L.liftArrow_seq]


theorem tan_eq (hf : (s L).StrictAt p f) {g : Mor X Y} (hg : (s L).Clear g) :
    g = (s L).tan p f ↔ (s L).q p 0 (g-f) = 0 := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,-,rfl⟩ := hg.rat
  obtain ⟨m,rfl⟩ := (clear_lift ..).mp hg
  rw [← L.liftArrow_sub,lift_tan,L.liftArrow_injective.eq_iff,
    (Bundle.map_injective _ _).eq_iff,
    p.toPoint.eq_tan_iff (L.wire_neutral X) (L.wire_neutral Y)
      (Stations.clear p X Y) h, obs_zero]
  rw [sub_eq_add_neg]
  exact (Bundle.rat_map ..).add h.rat.neg


theorem tan_clear (p : L.Pt) (hf : (s L).Clear f) :
    (s L).tan p f = f := by
  obtain ⟨u,-,rfl⟩ := hf.rat
  obtain ⟨m,rfl⟩ := (clear_lift ..).mp hf
  have z : tan L p ((W L X).map (W L Y) m) = m := by
    apply p.toPoint.faithful_neutral (L.wire_neutral X) (L.wire_neutral Y)
    dsimp only
    rw [read_tan (p.toPoint.probe.strictAt (Bundle.integral_map ..)),
      p.toPoint.rep.watch.sp_map]
  unfold tan at z
  rw [lift_tan,z]

end


omit [Stations L] in
private theorem clear_wr (hf : (s L).Clear f) (Z : B.R.NG) :
    (s L).Clear (f ▷ₐ Z) := by
  refine ⟨rat_wr' hf.rat Z,?_⟩
  rw [height_wr hf.rat,hf.ht,zero_mul]

theorem tan_wr (hf : (s L).StrictAt p f) (Z : B.R.NG) :
    (s L).tan p (f ▷ₐ Z) = (s L).tan p f ▷ₐ Z := by
  have a := clear_tan hf
  symm
  rw [tan_eq (product_point hf ((clear_strict (clear_id L Z)).strictAt p)).1
    (clear_wr a Z), ← sub_tMap]
  have k : (s L).rat ((s L).tan p f - f) := by
    rw [sub_eq_add_neg]
    exact rat_add a.rat (rat_neg hf.rat)
  rw [(wr_point p k Z).2,(tan_eq hf a).mp rfl,zero_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

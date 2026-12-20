/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)

section
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z : H.Obj}

theorem cancelₕ {f : X ⟶ₕ Y} (hf : f.Surjective)
    {g g' : Y ⟶ₕ Z} (h : g.comp f = g'.comp f) : g = g' := by
  apply Hom.ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  simpa using Hom.congr h x

theorem add_compₕ (g g' : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    (g+g').comp f = g.comp f + g'.comp f := Hom.ext fun _ => by simp

theorem comp_addₕ (g : Y ⟶ₕ Z) (f f' : X ⟶ₕ Y) :
    g.comp (f+f') = g.comp f + g.comp f' := Hom.ext fun _ => by simp

end

variable {s : Slot} {A D : z.mat} {i : k.Rix}

theorem act_lo (hs : z.Live s) (h : z.k.IntegralAt (k.prime i) A) :
    (k.act s i A).comp (k.lo s i) =
      (k.lo s i).comp (z.verY s (k.prime i) .canon .canon A) := by
  by_cases hit : k.Hit s i
  · have ok := z.okLocal_vertical.mpr h
    have c := z.coherent_vertical (k.prime i) A
    exact (z.beam_commOn (k.pairing s i) hs hit.low_le k.live_B le_rfl ok ok c c
      (by standardize; intros; rfl)).1
  · exact Hom.ext fun _ => k.miss_eq hit _ _

theorem act_hi (s) (h : z.k.IntegralAt (k.prime i) A) :
    (k.act s i A).comp (k.hi s i) =
      (k.hi s i).comp (z.verY k.B (k.prime i) .canon .canon A) := by
  have ok := z.okLocal_vertical.mpr h
  have c := z.coherent_vertical (k.prime i) A
  exact (z.beam_comm (k.pairing s i) ok ok c c (by standardize; intros; rfl)).2

theorem act_one (s i) : k.act s i 1 = Hom.id _ := by
  apply cancelₕ (k.hi_surj s i)
  rw [k.act_hi s (z.ok_one.integralAt _),
    z.verY_one k.live_B (k.has i) z.valid_canon, Hom.comp_id, Hom.id_comp]

theorem act_add (s) (h : z.k.IntegralAt (k.prime i) A) (d : z.k.IntegralAt (k.prime i) D) :
    k.act s i (A+D) = k.act s i A + k.act s i D := by
  have f := z.fliesV h k.B .canon
  have g := z.fliesV d k.B .canon
  have v := z.valid_canon
  apply cancelₕ (k.hi_surj s i)
  rw [k.act_hi s (z.fliesV_iff.mp (z.fliesV_add f g)),
    z.verY_add k.live_B (k.has i) v v f g,
    comp_addₕ, add_compₕ, k.act_hi s d, k.act_hi s h]

theorem act_mul (s) (h : z.k.IntegralAt (k.prime i) A) (d : z.k.IntegralAt (k.prime i) D) :
    k.act s i (A*D) = (k.act s i A).comp (k.act s i D) := by
  have f := z.fliesV h k.B .canon
  have g := z.fliesV d k.B .canon
  have v := z.valid_canon
  apply cancelₕ (k.hi_surj s i)
  rw [k.act_hi s (z.fliesV_iff.mp (z.fliesV_mul f g)),
    z.verY_mul k.live_B (k.has i) v v v f g,
    Hom.comp_assoc, k.act_hi s d, ← Hom.comp_assoc, ← Hom.comp_assoc, k.act_hi s h]

theorem act_comm (s) {x} (h : z.k.IntegralAt (k.prime i) A)
    (d : z.k.IntegralAt (k.prime i) (z.scalar x)) :
    (k.act s i A).comp (k.act s i (z.scalar x)) =
      (k.act s i (z.scalar x)).comp (k.act s i A) := by
  rw [← k.act_mul s h d, ← k.act_mul s d h, z.scalar_comm]

theorem tuned_canon (hs : z.Live s) (i) :
    k.tuned s i .canon = (k.act s i (z.powMat k.p₀ k.offset)).comp (k.lo s i) := by
  rw [tuned,z.changeY_self hs (k.has i) z.valid_canon,Hom.comp_id]

theorem act_tuned (hs : z.Live s) (h : z.k.IntegralAt (k.prime i) A) :
    (k.act s i A).comp (k.tuned s i .canon) =
      (k.tuned s i .canon).comp (z.verY s (k.prime i) .canon .canon A) := by
  have e :
      (k.act s i A).comp (k.act s i (z.powMat k.p₀ k.offset)) =
      (k.act s i (z.powMat k.p₀ k.offset)).comp (k.act s i A) :=
    k.act_comm s h ((z.ok_powMat k.p₀ k.offset).integralAt _)
  rw [k.tuned_canon hs i, ← Hom.comp_assoc, e, Hom.comp_assoc, k.act_lo hs h, Hom.comp_assoc]

theorem act_turn (s) (h : z.k.IntegralAt (k.prime i) A) (d) :
    (k.act s i A).comp (k.turn s d i) = (k.turn s d i).comp (k.act s i A) :=
  k.act_comm s h ((z.ok_scalar (k.dial_whole d i)).integralAt _)

theorem act_tunedAt (hs : z.Live s) (h : z.k.IntegralAt (k.prime i) A) (d) :
    (k.act s i A).comp (k.tunedAt s d i .canon) =
      (k.tunedAt s d i .canon).comp (z.verY s (k.prime i) .canon .canon A) := by
  rw [tunedAt, ← Hom.comp_assoc, k.act_turn s h, Hom.comp_assoc, k.act_tuned hs h, Hom.comp_assoc]

end OAI.NumberTheory.RankCircuits.SQ.Setup

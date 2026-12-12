module

public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Deep.Tray.Discrete

/-!
# Residue of U

At positive length, `U.residue` exhibits the residue log ring as the
reflection of the input P in integral associated log rings. (P may
be a pre-log ring.)

* `U.residue_ext`, `U.residueLift` the universal property.
* `U.residue_isIso` for integral log P.
* For cancellative P, `U.residue` is strict and iso on rings.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open Function

universe u v w

namespace PLRing

/-- Upgrade a pre-log ring to one higher common universe. -/
public lemma exists_up (P : PLRing.{u,v}) :
    ∃ (Q : PLRing.{max u v w, max u v w}) (f : P.Hom Q), f.IsIso := by
  let a : P.A ≃+* ULift.{max v w} P.A := ULift.ringEquiv.symm
  let b : P.M ≃* ULift.{max u w} P.M := MulEquiv.ulift.symm
  let Q : PLRing := {
    A := ULift P.A
    log := {
      M := ULift P.M
      α := a.toRingHom.toMonoidHom.comp (P.α.comp b.symm.toMonoidHom)
    }
  }
  let f : P.Hom Q := ⟨a.toRingHom, ⟨b.toMonoidHom, fun m =>
    congrArg (fun n => a (P.α n)) (b.symm_apply_apply m)⟩⟩
  exact ⟨Q, f, a.bijective, b.bijective⟩

end PLRing

namespace Tray

public lemma exists_discrete (P : PLRing.{u,v}) (hp : P.log.IsLog) (hc : IsCancelMul P.M) :
    ∃ (T : Tray.{max u v}) (e : P.Hom T.res), e.IsIso ∧ T.At 1 := by
  obtain ⟨Q, f, hf⟩ := PLRing.exists_up.{u,v,0} P
  exact ⟨discrete Q (hf.isLog hp) hf.cancel, (discreteRes ..).comp f,
    (discreteRes_isIso ..).comp hf, discrete_at _ _ _⟩

/-- For any discrete target, maps correspond to residue maps. -/
public lemma exists_res_lift {T S : Tray} (hs : S.At 1) (f : T.res.Hom S.res) :
    ∃ φ : T.Hom S, φ.res = f := by
  let e := S.discreteUnit_isIso hs
  refine ⟨(S.discreteUnit.symm e).comp (toDiscrete f), ?_⟩
  rw [Hom.comp_res, toDiscrete_res, ← PLRing.Hom.comp_assoc, ← discreteUnit_res,
    ← Hom.comp_res, Hom.symm_comp, Hom.id_res, PLRing.Hom.id_comp]

namespace U

variable {B T : Tray} {P Q : PLRing} {L : ℕ∞} {f : B.res.Hom P}

public section

lemma ext_discrete (ht : T.At 1) {φ ψ : (B.U L f).Hom T}
    (e : φ.res.comp (residue L f) = ψ.res.comp (residue L f)) :
    φ = ψ := by
  refine ext_J (J_eq_bot_of_at ht) (UBase.ext (ext_res ht ?_) e)
  change (φ.comp (base L f)).res = (ψ.comp (base L f)).res
  rw [Hom.comp_res, Hom.comp_res, ← comm, ← PLRing.Hom.comp_assoc, e, PLRing.Hom.comp_assoc]

lemma exists_discrete_lift (f : B.res.Hom P) (hL : 1 ≤ L) (ht : T.At 1)
    (g : P.Hom T.res) :
    ∃ φ : (B.U L f).Hom T, φ.res.comp (residue L f) = g := by
  obtain ⟨b, hb⟩ := exists_res_lift ht (g.comp f)
  let d : UBase f T := ⟨b, g, hb.symm⟩
  obtain ⟨φ, hφ⟩ := exists_under d (ht.mono hL)
  exact ⟨φ, congrArg UBase.residue hφ⟩

lemma residue_ext (hq : Q.log.IsLog) (hc : IsCancelMul Q.M)
    {g g' : (B.U L f).res.Hom Q}
    (h : g.comp (residue L f) = g'.comp (residue L f)) :
    g = g' := by
  obtain ⟨S, e, he, hs⟩ := exists_discrete Q hq hc
  obtain ⟨φ, hφ⟩ := exists_res_lift hs (e.comp g)
  obtain ⟨ψ, hψ⟩ := exists_res_lift hs (e.comp g')
  have h₁ : φ = ψ := ext_discrete hs (by
    rw [hφ, hψ, PLRing.Hom.comp_assoc, h, PLRing.Hom.comp_assoc])
  exact he.cancel_left.mp (by rw [← hφ, ← hψ, h₁])

lemma exists_residueLift (f : B.res.Hom P) (hL : 1 ≤ L)
    (hq : Q.log.IsLog) (hc : IsCancelMul Q.M) (g : P.Hom Q) :
    ∃ ψ : (B.U L f).res.Hom Q, ψ.comp (residue L f) = g := by
  obtain ⟨S, e, he, hs⟩ := exists_discrete Q hq hc
  obtain ⟨φ, hφ⟩ := exists_discrete_lift f hL hs (e.comp g)
  refine ⟨(e.symm he).comp φ.res, ?_⟩
  rw [PLRing.Hom.comp_assoc, hφ, ← PLRing.Hom.comp_assoc, PLRing.Hom.symm_comp,
    PLRing.Hom.id_comp]

section
variable (f)

/-- Extend to the residue. -/
def residueLift (hL : 1 ≤ L) (hq : Q.log.IsLog) (hc : IsCancelMul Q.M) (g : P.Hom Q) :
    (B.U L f).res.Hom Q :=
  (exists_residueLift f hL hq hc g).choose

@[simp] lemma residueLift_comp (hL : 1 ≤ L) (hq : Q.log.IsLog)
    (hc : IsCancelMul Q.M) (g : P.Hom Q) :
    (residueLift f hL hq hc g).comp (residue L f) = g :=
  (exists_residueLift f hL hq hc g).choose_spec

lemma residue_isIso (hL : 1 ≤ L) (hp : P.log.IsLog) (hc : IsCancelMul P.M) :
    (residue L f).IsIso := by
  obtain ⟨g, hg⟩ := exists_residueLift f hL hp hc (.id P)
  exact PLRing.Hom.isIso hg (residue_ext (res_isLog _) (res_cancel _) (by
    rw [PLRing.Hom.comp_assoc, hg, PLRing.Hom.comp_id, PLRing.Hom.id_comp]))

end

/-- Criterion identifying another model of residue. -/
lemma isIso_of_residue {j : (B.U L f).res.Hom Q} (hq : Q.log.IsLog)
    {g : P.Hom Q} (e : j.comp (residue L f) = g)
    (hs : g.log.IsStrict) (hr : Bijective g.ring) :
    j.IsIso := by
  let k := (residue L f).ring.comp
    (RingEquiv.ofBijective g.ring hr).symm.toRingHom
  have ek : k.comp g.ring = (residue L f).ring :=
    RingHom.ext fun x => congrArg (residue L f).ring
      ((RingEquiv.ofBijective g.ring hr).symm_apply_apply x)
  let i := PLRing.Hom.desc hs (res_isLog _) (residue L f) k ek
  have hi : i.comp g = residue L f := PLRing.Hom.desc_comp ..
  refine PLRing.Hom.isIso (g := i) (residue_ext (res_isLog _) (res_cancel _) ?_) ?_
  · rw [PLRing.Hom.comp_assoc, e, hi, PLRing.Hom.id_comp]
  · have t : (j.comp i).comp g = (PLRing.Hom.id Q).comp g := by
      rw [PLRing.Hom.comp_assoc, hi, e, PLRing.Hom.id_comp]
    refine (PLRing.Hom.strict_cancel hs hq ?_).mp t
    exact RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := hr.surjective x
      exact PLRing.Hom.congr_ring t y

lemma residue_logification_of_strict (f : B.res.Hom P) (hL : 1 ≤ L)
    (hq : Q.log.IsLog) (hc : IsCancelMul Q.M)
    {g : P.Hom Q} (hs : g.log.IsStrict) (hr : Bijective g.ring) :
    (residue L f).log.IsStrict ∧ Bijective (residue L f).ring := by
  obtain ⟨j, hj⟩ := exists_residueLift f hL hq hc g
  have k := isIso_of_residue hq hj hs hr
  have e : residue L f = (j.symm k).comp g :=
    k.cancel_left.mp (by rw [← PLRing.Hom.comp_assoc, PLRing.Hom.comp_symm, hj]; rfl)
  rw [e]
  exact ⟨k.symm.strict.comp hs, k.symm.ring_bijective.comp hr⟩

section
variable (f)

lemma residue_logification (hL : 1 ≤ L) (hc : IsCancelMul P.log.assoc.M) :
    (residue L f).log.IsStrict ∧ Bijective (residue L f).ring :=
  residue_logification_of_strict (g := P.log.toAssoc.bundle) f hL P.log.assoc_isLog hc
    P.log.toAssoc_strict bijective_id

lemma residue_strict (hL : 1 ≤ L) (hc : IsCancelMul P.M) :
    (residue L f).log.IsStrict :=
  (residue_logification f hL (by infer_instance)).1

lemma residue_ring_bijective (hL : 1 ≤ L) (hc : IsCancelMul P.M) :
    Bijective (residue L f).ring :=
  (residue_logification f hL (by infer_instance)).2

end

lemma map_res_isIso {B' : Tray} {f' : B'.res.Hom Q} {L' : ℕ∞}
    (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom Q) (h : p.comp f = f'.comp b.res)
    (hL' : 1 ≤ L') (hp : p.IsIso) :
    (map hle b p h).res.IsIso := by
  obtain ⟨j, hj⟩ := exists_residueLift f' hL' (res_isLog _) (res_cancel _)
    ((residue L f).comp (p.symm hp))
  apply PLRing.Hom.isIso (g := j)
  · apply residue_ext (res_isLog _) (res_cancel _)
    rw [PLRing.Hom.comp_assoc, map_residue, ← PLRing.Hom.comp_assoc, hj, PLRing.Hom.comp_assoc,
      PLRing.Hom.symm_comp, PLRing.Hom.comp_id, PLRing.Hom.id_comp]
  · apply residue_ext (res_isLog _) (res_cancel _)
    rw [PLRing.Hom.comp_assoc, hj, ← PLRing.Hom.comp_assoc, map_residue, PLRing.Hom.comp_assoc,
      PLRing.Hom.comp_symm, PLRing.Hom.comp_id, PLRing.Hom.id_comp]

lemma shorter_res_isIso {L' : ℕ∞} (hle : L' ≤ L) (f : B.res.Hom P) (hL' : 1 ≤ L') :
    (shorter hle f).res.IsIso :=
  map_res_isIso _ _ _ _ hL' PLRing.Hom.id_isIso

end
end U

public lemma plusBase_res_isIso (T : Tray) {L : ℕ∞} (hL : 1 ≤ L) :
    (T.plusBase L).res.IsIso := by
  rw [plusBase_res]
  exact U.residue_isIso _ hL T.res_isLog T.res_cancel

end Tray
end OAI.NumberTheory.Transcendence

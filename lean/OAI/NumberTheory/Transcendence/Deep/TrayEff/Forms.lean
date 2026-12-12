module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.FormsSemi
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.WordsEff
import OAI.NumberTheory.Transcendence.Deep.TrayEff.Compile
import OAI.NumberTheory.Transcendence.Deep.LDR.ToOmega
import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Semidecision of ordinary de Rham relations

Compile trays once more, imposing J = 0. The effective weakly
universal tray then reflects de Rham relations.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Effective.FormsSemi

open Deep.LDR Tray UnivTray CategoryTheory

section
variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A)

abbrev p : PA R := ⟨(Prelog.triv A).bundle, f⟩

abbrev q (A : Type) [CommRing A] := (Prelog.units A).bundle

abbrev edge : (basic R).res.Hom (q A) :=
  basicResLift (Prelog.units_isLog A) f

lemma hc : IsCancelMul (p f).M := by infer_instance

abbrev full := PA.Full.tray (p f) (hc f)
abbrev anchor := PA.Full.anchor (p f) (hc f)

abbrev inclusion : (q A).Hom (full f).src :=
  (Prelog.unitsHom (full f).isLog (p f).diff.base.toRingHom).bundle


def data : UData (edge f) (full f) where
  base := anchor f
  residue := (full f).red.comp (inclusion f)
  comm := by
    refine basicRes_ext (full f).res_isLog fun r => ?_
    rw [PLRing.Hom.comp_ring, RingHom.comp_apply, edge, basicResLift_ring,
      ← red_basicEquiv, (anchor f).res_red_ring]
    rfl
  x := (inclusion f).ring
  m := (inclusion f).map
  red_x _ := rfl
  red_m _ := rfl

variable {T : Tray.{0}} (d : UData (edge f) T)

lemma lift (j : T.J = ⊥) :
    ∃ g : p f ⟶ src d.base, ∀ a, g.ring a = d.x a := by
  have i := (T.red_isIso j).ring_bijective.injective
  let k : A →+* T.deg0 := {
    toFun := d.x
    map_zero' := i (by simp)
    map_one' := i (by simp)
    map_add' _ _ := i (by simp)
    map_mul' _ _ := i (by simp) }
  refine ⟨⟨(Prelog.trivHom _ k).bundle, RingHom.ext fun r => ?_⟩, fun _ => rfl⟩
  change d.x (f r) = d.base.f0 (basicEquiv R r)
  apply i
  rw [d.red_x, ← d.base.res_red_ring, red_basicEquiv,
    ← basicResLift_ring (P := q A) (Prelog.units_isLog A) f r]
  exact PLRing.Hom.congr_ring d.comm _

def read (l : DWords A) : T :=
  l.eval (fun a => (d.x a : T)) (fun a => T.d (d.x a))

lemma map_read {S : Tray.{0}} (e : UData (edge f) S) (φ : T.Hom S)
    (h : ∀ a, φ.f0 (d.x a) = e.x a) (l : DWords A) :
    φ.f (read f d l) = read f e l := by
  have k (a) : φ.f (d.x a) = e.x a := congrArg GA.Piece.val (h a)
  simp only [read, DWords.map_eval, φ.map_d, k]

lemma reflect (h : Weak ⊤ true d) (l : DWords A) :
    read f (data f) l = 0 ↔ read f d l = 0 := by
  constructor
  · obtain ⟨g, hg⟩ := lift f d (h.bot rfl)
    let φ := PA.Full.lift (hc f) d.base g
    rw [← map_read f (data f) d φ (fun a =>
      (PLRing.Hom.congr_ring (PA.Full.lift_ι (hc f) d.base g) a).trans (hg a))]
    exact fun e => by rw [e, map_zero]
  · obtain ⟨φ, hφ⟩ := h.maps _ (data f) (by simp) (fun _ => PA.Full.J ..)
    rw [← map_read f d _ φ (UData.congr_x hφ)]
    exact fun e => by rw [e, map_zero]

lemma full_read (l : DWords A) :
    l.eval (p f).diff.of (p f).diff.Dx = read f (data f) l := by
  have k : ⇑(p f).diff.Dx = fun a => (p f).diff.cdga.d ((p f).diff.of a) :=
    funext fun a => ((p f).diff.d_of a).symm
  rw [k]
  rfl

end

public theorem assemblyStep : FormsSemi := by
  eff_intro' R A f l
  eff_obtain T d a m h := weak R (q A) ⊤ (edge f) true
  · eff_split
    · eff
    eff_split
    · eff_change enumRing A ∧ₑ mulOps Aˣ ∧ₑ semiEqE Aˣ ∧ₑ enumerate Aˣ ∧ₑ
        getE (fun x : Aˣ => x.val)
      eff
    eff_split
    · eff
    eff_intro r
    rw [edge, basicResLift_ring]
    eff
  · eff
  eff_change semi (DWords.eval (p f).diff.of (p f).diff.Dx l = 0)
  rw [full_read, reflect f d h]
  unfold read
  eff

end OAI.NumberTheory.Transcendence.Effective.FormsSemi

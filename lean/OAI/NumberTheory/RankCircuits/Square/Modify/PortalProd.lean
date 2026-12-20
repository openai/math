/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Valid
public import OAI.NumberTheory.RankCircuits.HX.RollPi
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Portal

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z X' Y' Z' : H.Obj}
  {s : Obs G}

section

variable (P : Portal X X') (Q : Portal Y Y')

abbrev prod : Portal (X ×ₕ Y) (X' ×ₕ Y') :=
  ⟨P.src ×ₕ Q.src, P.i.prod Q.i, P.j.prod Q.j⟩

@[legal] theorem legal_prod : Legal (@prod G _ H) := by unfold prod; legal

theorem sees_prod {x : (X ×ₕ Y).El s} {x' : (X' ×ₕ Y').El s} :
    (P.prod Q).Sees x x' ↔ P.Sees x.fst x'.fst ∧ Q.Sees x.snd x'.snd := by
  simp [Sees,prod,El.exists_pair,El.ext_iff]
  aesop

theorem maps_fst : (P.prod Q).Maps P (Hom.fst ..) (Hom.fst ..) := by
  intro x x' h
  simpa using ((sees_prod ..).mp h).1

theorem maps_snd : (P.prod Q).Maps Q (Hom.snd ..) (Hom.snd ..) := by
  intro x x' h
  simpa using ((sees_prod ..).mp h).2

theorem maps_inl : P.Maps (P.prod Q) (Hom.inl ..) (Hom.inl ..) := by
  intro x x' h
  simp [sees_prod,h,Q.zero]

theorem maps_inr : Q.Maps (P.prod Q) (Hom.inr ..) (Hom.inr ..) := by
  intro x x' h
  simp [sees_prod,h,P.zero]

theorem lattice_prod :
    (P.prod Q).lattice = P.lattice.prod Q.lattice :=
  Curve.Bundle.range_prod_eq _ _

theorem ker_prod (f : X ⟶ₕ X') (g : Y ⟶ₕ Y') :
    (f.prod g).ker = f.ker.prod g.ker := by
  ext; simp [El.ext_iff]

variable {P Q} [H.Rolls] {B : G.R}

theorem rollIm_prod (B : G.R) :
    (X ×ₕ Y).rollIm B = (X.rollIm B).prod (Y.rollIm B) := by
  ext; simp [hx_mem, El.exists_pair, El.ext_iff]

theorem Valid.prod (hp : P.Valid B) (hq : Q.Valid B) :
    (P.prod Q).Valid B where
  injective := by
    rw [← Hom.ker_eq_bot_iff]
    simp only [Portal.prod, ker_prod, hp.injective.ker, hq.injective.ker]
    ext; simp [El.ext_iff]
  suffix_le := by
    rw [lattice_prod, rollIm_prod]
    intro s x hx
    obtain ⟨e,f⟩ := Sub.mem_prod.mp hx
    exact Sub.mem_prod.mpr ⟨hp.suffix_le e,hq.suffix_le f⟩
  surjective := by
    rw [← Hom.range_eq_top_iff]
    simp only [Portal.prod, Curve.Bundle.range_prod_eq,
      hp.surjective.range, hq.surjective.range]
    ext; simp
  ker := by simp only [Portal.prod, ker_prod, hp.ker, hq.ker, rollIm_prod]

end

variable {I : NSA.Obj.{0}} [G.Small I]
  {A A' : I → H.Obj} (P : ∀ i, Portal (A i) (A' i))

abbrev pi : Portal (Πₕ i, A i) (Πₕ i, A' i) :=
  ⟨Πₕ i, (P i).src, Hom.block (fun i => (P i).i), Hom.block (fun i => (P i).j)⟩

@[legal] theorem legal_pi : Legal (@pi G _ H) := by unfold pi; legal

theorem maps_eval (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal) (hP : Legal P := by legal) :
    (pi P).Maps (P i) (Hom.eval A i) (Hom.eval A' i) := by
  rintro _ _ ⟨z,rfl,rfl⟩
  exact ⟨z.eval i, by simp (disch := licit) [pi]⟩

theorem maps_single (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal) (hP : Legal P := by legal) :
    (P i).Maps (pi P) (Hom.single A i) (Hom.single A' i) := by
  rintro _ _ ⟨z,rfl,rfl⟩
  exact ⟨Hom.single (fun i => (P i).src) i z, by simp (disch := licit) [pi]⟩

theorem lattice_pi
    (hA : Legal A := by legal) (hA' : Legal A' := by legal) (hP : Legal P := by legal) :
    (pi P).lattice = Sub.pi (fun i => (P i).lattice) := by
  exact Hom.range_block (g:=fun i => (P i).i)

theorem valid_pi [H.Rolls] {B : G.R} (h : ∀ i, (P i).Valid B)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal) (hP : Legal P := by legal) :
    (pi P).Valid B where
  injective := by
    rw [← Hom.ker_eq_bot_iff]
    simp (disch := licit) [pi, Hom.ker_block, (h _).injective.ker]
  suffix_le := by
    rw [lattice_pi P, rollIm_pi]
    exact Sub.pi_mono (fun i => (h i).suffix_le)
  surjective := by
    rw [← Hom.range_eq_top_iff]
    simp (disch := licit) [pi, Hom.range_block, (h _).surjective.range]
  ker := by simp (disch := licit) [pi, Hom.ker_block, (h _).ker, rollIm_pi]

end Portal
end OAI.NumberTheory.RankCircuits.Square

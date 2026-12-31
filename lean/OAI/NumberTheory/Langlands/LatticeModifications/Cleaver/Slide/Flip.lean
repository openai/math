module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Platen
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedSale

/-! # Lamp identification -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open _root_.CategoryTheory DG Lab Probe

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
variable {L : Lab ι} {U : Studio ι} {V : Studio κ} {m : Seal.Mode}
variable {P : U.test.Pencil d s} {Q : V.test.Pencil d t}
variable {A : Mint V.heart} {α : AF U.heart.C V.heart.C}
variable {e : U.seed.Map V.seed}
variable {W : Venue L}
variable {θ : ((U.stage L).sec m).C ⟶ W.C}
variable {g : V.test.Rep A.metal.C ⟶ W.C}
variable (s₀ : RollSlide P Q A α e)
    (w : ((U.stage L).gen m).post θ.h ≅ ((V.shadow A).pre e).post g.h)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    {R : Metal} {F : A.metal.C ⟶ R.C}
    {J : Light W.C R d}

variable [CanvasLaw]

private theorem shines_unique {C : Scene L}
    {J K : Light ((C.sec m).C) R d} (c : C.Ready)
    (h : R.Good) (s₀ : s.Covers L)
    (j : Light.Shines J L s (C.sec m).P.price 1)
    (k : Light.Shines K L s (C.sec m).P.price 1)
    (i : J.h ≅ K.h) :
    J = K := by
  classical
  choose! a ha ga using fun z hz => @s₀ z hz
  let p := fun z => R.tariff h d (a z)
  have hp (z) : m.Complete (p z) :=
    m.complete (Probe.complete d ⟨R.price,h.complete⟩ (a z))
  refine c.unique (r := 1) (s := 1) (fun z _ => hp z)
    ⟨⟨(C.gen m).postIso i⟩, ?_⟩ ⟨⟨Iso.refl _⟩, ?_⟩
  · intro z hz
    have e := (j (ha z hz) (by rwa [ga z hz])).shows h
    rw [ga z hz] at e
    exact e
  · intro z hz
    have e := (k (ha z hz) (by rwa [ga z hz])).shows h
    rw [ga z hz] at e
    exact e
-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

theorem flip
    (eqn : g ≫ J = Light.post (N := R) (Q.light A.metal) F)
    {b} (v : U.Valid L b)
    (covers : s.Covers L) (hi : U.High P)
    (a : (A.pull α).Good 1) (r : R.Good) (f : F.Shows A.metal.price R.price 1)
    (p : (U.stage L).Runs m W.P.price 1 θ)
    (j : Light.Shines J L s W.P.price 1) :
    Nonempty (Window s₀ w x y R F J) := by
  have one : Light.Shines (oldLight L U m P α F) L s
      ((U.stage L).sec m).P.price 1 := by
    simpa only [mul_one] using! (v.shines m a P).post a.metal f
  have two : Light.Shines (θ ≫ J) L s ((U.stage L).sec m).P.price 1 := by
    simpa only [mul_one] using! j.comp p
  obtain ⟨l⟩ := v.ready.lampSquare r w
    (positive_post (hi.positive (A.pull α)) f)
    (oldFrame P F x) (paidFrame s₀ y eqn) covers one two
  refine ⟨⟨shines_unique v.ready r covers two one (θ.hComp J ≪≫ l.iso), eqn,
    fun a => l.line a ≪≫ oldLine L U m P α F a,
    paidLine eqn, fun i a u => ?_⟩⟩
  have z := l.line_sq i a u
  erw [oldFrame_hom, paidFrame_hom] at z
  rw [Iso.trans_hom,NatTrans.comp_app,Category.assoc]
  exact z

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide

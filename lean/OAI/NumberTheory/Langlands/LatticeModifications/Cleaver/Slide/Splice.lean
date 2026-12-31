module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Sun

/-! # Splicing a window to receipts at sunny slots -/

@[expose] public noncomputable section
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

open Cache Filter
variable {K : Type} [GeneralizedBooleanAlgebra K]

def Gilt (Ω : K) (R : Metal) (r : Row K R.C.Obj) :=
  ∀ q, (q ≅ r) → Rich Ω R q ∧ q.Both (R.price.Icc 0 0)

section
variable {Ω : K} {r p q : Row K R.C.Obj}

theorem Gilt.sun
    (h : Gilt Ω R r)
    (a : p ≅ r) (b : q ≅ r)
    (f : p.src ≅ q.src)
    (eq : a.hom.src = f.hom ≫ b.hom.src) :
    Sun Ω R p q f := by
  obtain ⟨v,w⟩ := h p a
  obtain ⟨u,t⟩ := h q b
  refine ⟨v,u,w,t,a ≪≫ b.symm, ?_⟩
  change a.hom.src ≫ (Row.srcIso b).inv = _
  rw [Iso.comp_inv_eq,eq]
  rfl

end

variable {i : U.seed.Obj}
variable {r : Row K ((U.stage L).sec m).C.Obj} {p : Row K (V.test.Rep A.metal.C).Obj}

variable {s₀ w x y}

/-- At a paid active point: a single row evaluated both ways.
Compatibility on sources recorded via credits from the coin slots. -/
structure Splice (s₀ : RollSlide P Q A α e)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    (F : A.metal.C ⟶ R.C) (Ω : K)
    (r : Row K ((U.stage L).sec m).C.Obj) (p : Row K (V.test.Rep A.metal.C).Obj)
    (f : r.src ≅ ((U.stage L).gen m).obj i)
    (g : p.src ≅ (V.shadow A).obj (e.obj i))
    (a : Line ℚ d) where
  live : (U.film P).live i a
  z : Row K A.metal.C.Obj
  gilt : Gilt Ω R (z.map F.h)
  left : ((A.pull α).up.obj ((U.film P).obj i a)) ⟶ z.src
  right : A.up.obj ((V.film Q).obj (e.obj i) a) ⟶ z.src
  transfer : (s₀.iso i a live).hom ≫ left = right
  old : r.map (U.seen L m (A.pull α) (P.f.obj a)) ≅ z
  new : p.map (trace (Q.f.obj a) A) ≅ z
  bare : old.hom.src =
    (U.seen L m (A.pull α) (P.f.obj a)).map f.hom ≫
    (x.iso i (P.f.obj a) live).hom ≫ left
  paid : new.hom.src =
    (trace (Q.f.obj a) A).map g.hom ≫
    (coin y _ _ (s₀.live live)).hom ≫ right
def fuse
    (w : ((U.stage L).gen m).post θ.h ≅ ((V.shadow A).pre e).post g.h)
    {r₀ : ((U.stage L).sec m).C.Obj} {p₀ : (V.test.Rep A.metal.C).Obj}
    (f : r₀ ≅ ((U.stage L).gen m).obj i)
    (k : p₀ ≅ (V.shadow A).obj (e.obj i)) :
    θ.h.obj r₀ ≅ g.h.obj p₀ :=
  θ.h.mapIso f ≪≫
  ⟨w.hom.app i,w.inv.app i,congrArg (fun v => v.app i) w.hom_inv_id,
    congrArg (fun v => v.app i) w.inv_hom_id⟩ ≪≫
  g.h.mapIso k.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide

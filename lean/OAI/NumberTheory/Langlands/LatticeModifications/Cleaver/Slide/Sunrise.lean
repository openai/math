module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Glue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Ink

/-! # Sunrise along an old source with paid companion -/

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


variable {C : Type} [SmallCategory C]

/-- Normalization against the same seed vertices. Each edge is either
zero on both sides or accounted for by some common raw arrow. (No
linearity or consistency of the witnesses themselves.) -/
structure Sunrise (s₀ : RollSlide P Q A α e)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    (F : A.metal.C ⟶ R.C) (Ω : K)
    (r : Row K (C ⥤ ((U.stage L).sec m).C.Obj))
    (p : Row K (C ⥤ (V.test.Rep A.metal.C).Obj)) where
  peg : C → U.seed.Obj
  f (a) : r.src.obj a ≅ ((U.stage L).gen m).obj (peg a)
  k (a) : p.src.obj a ≅ (V.shadow A).obj (e.obj (peg a))
  via {a b} (u : a ⟶ b) :
    (r.src.map u = 0 ∧ p.src.map u = 0) ∨
    ∃ z : U.seed.edge (peg a) (peg b),
      r.src.map u ≫ (f b).hom = (f a).hom ≫ ((U.stage L).gen m).map z ∧
      p.src.map u ≫ (k b).hom = (k a).hom ≫ ((V.shadow A).pre e).map z
  rays (a : C) : ∀ᶠ z in atTop,
    Nonempty (Splice s₀ x y F Ω (r.app a) (p.app a) (f a) (k a) (bundle d z))
-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
variable {s₀ x y} {Ω : K}
variable {r : Row K (C ⥤ ((U.stage L).sec m).C.Obj)} {p : Row K (C ⥤ (V.test.Rep A.metal.C).Obj)}

private theorem nat (h : Sunrise s₀ x y F Ω r p) {a b} (u : a ⟶ b) :
    θ.h.map (r.src.map u) ≫ (fuse w (h.f b) (h.k b)).hom =
      (fuse w (h.f a) (h.k a)).hom ≫ g.h.map (p.src.map u) := by
  rcases h.via u with eq | ⟨z, e₁, e₂⟩
  · rw [eq.1,eq.2]; simp
  have sq :
      θ.h.map (((U.stage L).gen m).map z) ≫ w.hom.app (h.peg b) =
        w.hom.app (h.peg a) ≫ g.h.map (((V.shadow A).pre e).map z) :=
    w.hom.naturality z
  change _ ≫ θ.h.map (h.f b).hom ≫ w.hom.app _ ≫ g.h.map (h.k b).inv =
    (θ.h.map (h.f a).hom ≫ w.hom.app _ ≫ g.h.map (h.k a).inv) ≫ _
  rw [← Category.assoc, ← θ.h.map_comp, e₁,
      θ.h.map_comp, Category.assoc, Category.assoc _ (_ ≫ g.h.map (h.k a).inv)]
  congr 1
  rw [← Category.assoc, sq, Category.assoc, Category.assoc]
  congr 1
  rw [← g.h.map_comp, ← g.h.map_comp]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← e₂]
  simp
variable [RoofLaw] {w}

theorem Sunrise.day
    (h : Sunrise s₀ x y F Ω r p) (win : Window s₀ w x y R F J) :
    Daylit (Scanner.scan R J) Ω (soak θ.rep r) (soak g.rep p) :=
  ⟨NatIso.ofComponents (fun a => fuse w (h.f a) (h.k a)) (fun u => nat w h u),
    fun a => sunny win (h.rays a)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide

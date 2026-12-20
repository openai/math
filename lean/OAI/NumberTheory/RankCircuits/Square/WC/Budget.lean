/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Damage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

/-- Price tag: pole upper bound through σ (and σ coarser than the
rebate scale). -/
@[trop_unfold]
def Budget (a : W.Bundle X X') (σ : Scale) (b : W.Bundle Y Y') (f : X ⟶ₕ Y) (c : ℝˢ) :=
  σ ≤ t.r ∧ a.pole b f ≤ₐ[σ.v] c

variable {a : W.Bundle X X'} {b : W.Bundle Y Y'} {d : W.Bundle Z Z'}
  {f : X ⟶ₕ Y} {c e : ℝˢ}

theorem Budget.pole (h : a.Budget σ b f c) : a.pole b f ≤ₐ[σ.v] c := h.2

theorem Budget.relax (h : a.Budget σ b f c) (k : c ≤ₐ[σ.v] e) : a.Budget σ b f e := by
  trop -triggers

theorem Budget.coarsen {τ : Scale} (h : a.Budget σ b f c) (k : τ ≤ σ) :
    a.Budget τ b f c := by trop -triggers

variable [C.Compact] [W.Graded]

theorem Arrow.budget {f'} (h : a.Arrow b f f') (hs : σ ≤ t.r) : a.Budget σ b f 0 := by
  rtrop -triggers only [hs,h.pole,t.gaps]

theorem Budget.comp {g : Y ⟶ₕ Z} (k : b.Budget σ d g e) (h : a.Budget σ b f c) :
    a.Budget σ d (g.comp f) (c + e) := by
  rtrop -triggers only [h,k,a.pole_comp b d f g,t.gaps]

theorem Budget.inverse (h : a.Budget σ b f c)
    (g : Y ⟶ₕ X) (hfg : f.comp g = Hom.id _) (hgf : g.comp f = Hom.id _) :
    b.Budget σ a g (c + (b.vol - (a.vol : ℝˢ))) := by
  rtrop -triggers only [h,a.pole_inverse b f g hfg hgf,t.gaps]

theorem Budget.reverse {Y' : HPrime → H.Obj} {b : W.Bundle X Y'}
    (h : a.Budget σ b (Hom.id _) c) :
    b.Budget σ a (Hom.id _) (c + (b.vol - (a.vol : ℝˢ))) :=
  h.inverse _ (Hom.comp_id _) (Hom.id_comp _)

theorem Budget.grade (h : a.Budget σ b f c) (U : X.Sub) (V : Y.Sub) :
    a.d U + (b.d V : ℝˢ) ≤ₐ[σ.v]
      a.d (f.stop U V) + (b.d (f.pass U V) : ℝˢ) + c := by
  rtrop -triggers only [h,a.grade b f U V,t.gaps]

theorem Budget.push_inj (h : a.Budget σ b f c) (hi : f.Injective) (U : X.Sub) :
    a.d U ≤ₐ[σ.v] b.d (f.image U) + c := by
  rtrop -triggers only [h,a.push_inj b f hi U,t.gaps]

theorem Budget.change {b : W.Bundle X Y'}
    (h : a.Budget σ b (Hom.id _) c) (U : X.Sub) :
    a.d U ≤ₐ[σ.v] b.d U + c := by
  have e : (Hom.id _).image U = U := by ext; simp [hx_mem]
  simpa only [e] using h.push_inj (by intro _ _ _; simp) U

theorem Budget.pair {g : X ⟶ₕ Z} (h : a.Budget σ b f c) (k : a.Budget σ d g e) :
    a.Budget σ (b ×ᵥ d) (f.pair g) (c+e) := by
  rtrop -triggers only [h,k,a.pole_pair b d f g,t.gaps]

theorem Budget.copair {g : Z ⟶ₕ Y} (h : a.Budget σ b f c) (k : d.Budget σ b g e) :
    (a ×ᵥ d).Budget σ b (f.copair g) (c+e) := by
  rtrop -triggers only [h,k,a.pole_copair d b f g,t.gaps]

theorem Budget.add {g : X ⟶ₕ Y} (h : a.Budget σ b f c) (k : a.Budget σ b g e) :
    a.Budget σ b (f+g) (c+e) := by
  rtrop -triggers only [h,k,a.pole_add b f g,t.gaps]

theorem Budget.neg (h : a.Budget σ b f c) : a.Budget σ b (-f) c := by
  rtrop -triggers only [h,a.pole_neg b f,t.gaps]

theorem Budget.prod {R : C.Obj} {R' : HPrime → H.Obj} {r : W.Bundle R R'}
    {g : Z ⟶ₕ R} (h : a.Budget σ b f c) (k : d.Budget σ r g e) :
    (a ×ᵥ d).Budget σ (b ×ᵥ r) (f.prod g) (c+e) := by
  rtrop -triggers only [h,k,a.pole_prod b d r f g,t.gaps]

end Curve.Bundle

namespace Curve.Bundle

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  [C.Compact] [W.Graded]
  {X Y : C.Obj} {X' Y' X₀ Y₀ : HPrime → H.Obj}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {f : X ⟶ₕ Y} {c : ℝˢ}

theorem Budget.afford (h : a.Budget σ b f c) (hc : t.r.Mod c) :
    t.r.Mod (a.pole b f) := by
  trop -triggers only [h,hc,a.pole_nonneg b f,t.gaps]

omit [C.Compact] [W.Graded] in
theorem Shrink.budget {i} (h : a.Shrink a₀ i) (hs : σ ≤ t.r) :
    a₀.Budget σ a (Hom.id _) 0 := by
  trop -triggers only [hs,h.pole_zero,t.gaps]

/-- Expand the source model and shrink the target model,
provided the map still specialises everywhere. -/
theorem Budget.refine {i j} (h : a₀.Budget σ b f c) (hc : t.r.Mod c)
    (r : a.Shrink a₀ i) (s : b.Shrink b₀ j)
    (k : ∀ p, p ∈ t.pays → ∃ g, a.Spec b₀ p f g) :
    a.Budget σ b₀ f c := by
  have w (p) (hp : p ∈ t.pays) : ∃ g, a.Spec b p f g := by
    obtain ⟨_,spec⟩ := k p hp
    have t := (s.spec hp).comp spec
    rw [Hom.id_comp] at t
    exact ⟨_,t⟩
  have v (p) (hp : p ∈ t.pays) : ∃ g, a₀.Spec b p f g := by
    obtain ⟨_,spec⟩ := w p hp
    have t := spec.comp (r.spec hp)
    rw [Hom.comp_id] at t
    exact ⟨_,t⟩
  have pf := (r.mod_pole (.refl b) f).mp (h.afford hc)
  have eq₁ := r.pole_eq (.refl b) f pf (fun p hp => .inl ⟨w p hp,v p hp⟩)
  have eq₂ := (Shrink.refl a).pole_eq s f pf (fun p hp => .inl ⟨w p hp,k p hp⟩)
  trop -triggers only [eq₁,eq₂,h,t.gaps]

end Curve.Bundle

end OAI.NumberTheory.RankCircuits.Square

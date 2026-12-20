/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {X₀ Y₀ : HPrime → H.Obj}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

/-- Effect on pole locally: graph wear minus source wear. -/
def damage (a : W.Bundle X X') (b : W.Bundle Y Y')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p)
    (f : X ⟶ₕ Y) (p : HPrime) : G.R :=
  (a ×ᵥ b).wear (fun p => (i p).prod (j p)) f.graph p - a.wear i ⊤ p

@[legal] theorem legal_damage : Legal (@damage G _ C _ H t W) := by unfold damage; legal

/-- Formula for damage at a prime where the map specialises. -/
theorem Spec.damage_eq [W.Sound] {f f'} (hf : a.Spec b p f f')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p) :
    a.damage b i j f p = (f'.image (i p).range).leak (j p).range := by
  rw [damage,a.wear_top i hf.mem,wear,hf.graph,range_prod_eq,Hom.leak_image]
  have e : f'.graph ⊓ (i p).range.prod (j p).range =
      f'.graphOver ((i p).range ⊓ f'.preimage (j p).range) := by
    ext x
    by_cases h : f' x.fst = x.snd <;> simp [h]
  rw [Sub.leak,Sub.leak,e,Hom.dim_graphOver,Hom.dim_graph]
  abel

theorem damage_zero (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) (hi : (i p).Surjective) (hj : (j p).Surjective) :
    a.damage b i j f p = 0 := by
  have etop : (⊤ : (X' p).Sub).prod (⊤ : (Y' p).Sub) = ⊤ := by ext; simp
  simp [damage,wear,range_prod_eq,hi.range,hj.range,etop]

theorem pole_affordable [C.Compact] [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) :
    t.r.Mod (a.pole b f) ↔ t.r.Mod ((a ×ᵥ b).d f.graph) := by
  unfold pole
  rtrop

namespace Shrink

variable (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s)
include h k

theorem legal_damage_p (f : X ⟶ₕ Y) : Legal (a.damage b i j f) := by
  have hx : Legal X₀ := a₀.legal_hot
  have hy : Legal Y₀ := b₀.legal_hot
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  have hi : Legal i := h.legal_i
  have hj : Legal j := k.legal_i
  legal

variable [C.Compact] [W.Graded]

theorem mod_pole (f : X ⟶ₕ Y) :
    t.r.Mod (a₀.pole b₀ f) ↔ t.r.Mod (a.pole b f) := by
  rw [pole_affordable,pole_affordable]
  exact (h.prod k).mod_degree _

/-- Pole change is the sum of local damage. -/
theorem pole_change (f : X ⟶ₕ Y) (pf : t.r.Mod (a.pole b f)) :
    a₀.pole b₀ f =ₐ[s.v] a.pole b f + Scale.sumOn t.pays (a.damage b i j f) := by
  have d := (h.prod k).degree ((a.pole_affordable b f).mp pf)
  have e := h.volume
  have z : Scale.sumOn t.pays (a.damage b i j f) =
      (a ×ᵥ b).fee (fun p => (i p).prod (j p)) f.graph - a.fee i ⊤ :=
    Scale.sumOn_sub t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _)
  rw [z]
  unfold pole
  rtrop -triggers only [d,e]

/-- In particular the pole doesn't change when both the larger and smaller
labels specialise (at primes where the shrinking matters). -/
theorem pole_eq (f : X ⟶ₕ Y) (pf : t.r.Mod (a.pole b f))
    (hf : ∀ p ∈ t.pays, ((∃ g, a.Spec b p f g) ∧ (∃ g, a₀.Spec b₀ p f g)) ∨
      ((i p).Surjective ∧ (j p).Surjective)) :
    a₀.pole b₀ f =ₐ[s.v] a.pole b f := by
  have d := h.pole_change k f pf
  have e : Scale.sumOn t.pays (a.damage b i j f) = 0 := by
    rw [← reval_zero (HMeasure.count t.pays)]
    refine Scale.sumOn_congr t.pays (h.legal_damage_p k f) ?_ ?_
    · legal
    · intro p hp
      rcases hf p hp with ⟨⟨g,hg⟩,⟨g₀,hg₀⟩⟩ | ⟨e₁,e₂⟩
      · rw [hg.damage_eq, Sub.leak_eq_zero]
        have u := hg.comp (h.spec hp)
        have v := (k.spec hp).comp hg₀
        rw [Hom.comp_id] at u
        rw [Hom.id_comp] at v
        rw [← Hom.image_top,← Hom.image_comp,u.unique v,Hom.image_comp]
        exact Hom.image_le_range ..
      · exact damage_zero _ _ _ e₁ e₂
  rtrop -triggers only [d,e]

end Shrink

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square

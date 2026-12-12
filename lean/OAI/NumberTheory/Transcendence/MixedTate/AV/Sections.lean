module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Local sections and trivializations for extensions
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace CategoryTheory.IsPullback

universe u

lemma of_sftPt {S : Scheme.{u}} {P X Y Z : SFT S} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (inj : ∀ {R : Type u} [CommRing R] {s : S.pt R} {z z' : P.pt s},
      a.pt z = a.pt z' → b.pt z = b.pt z' → z = z')
    (surj : ∀ {R : Type u} [CommRing R] {s : S.pt R} (x : X.pt s) (y : Y.pt s),
      f.pt x = g.pt y → ∃ z, a.pt z = x ∧ b.pt z = y) :
    IsPullback a b f g := by
  refine SFT.isPullback_of_hom (of_pt (congrArg SFT.Hom.hom w) ?_ ?_)
  · intro R _ z z' e e'
    exact congrArg Subtype.val (inj (z := ⟨z,rfl⟩) (z' := ⟨z',by
      rw [← a.pt_over, ← a.pt_over z, e]⟩) (Subtype.ext e) (Subtype.ext e'))
  · intro R _ x y e
    obtain ⟨z,h,h'⟩ := surj ⟨x,rfl⟩ ⟨y,by rw [← g.pt_over, ← f.pt_over x, e]⟩ (Subtype.ext e)
    exact ⟨z.val, congrArg Subtype.val h, congrArg Subtype.val h'⟩

end CategoryTheory.IsPullback

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S} {X : SFT S}
variable {R : Type} [CommRing R] {s : S.pt R}

namespace Extension

/-- Product chart from a section. -/
def chart (i : G ⟶ H) (σ : X ⟶ H.alg) : X.prod G.alg ⟶ H.alg :=
  H.ofPt (fun t => H.run ((SFT.fst _ _) ≫ σ) t + i.pt _ (G.run (SFT.snd _ _) t))
    (by intros; rw [run_map, run_map, i.naturality, map_add])

lemma run_chart (i : G ⟶ H) (σ : X ⟶ H.alg) (t : (X.prod G.alg).pt s) :
    H.run (chart i σ) t =
      H.run σ ((SFT.fst _ _).pt t) + i.pt _ (G.run (SFT.snd _ _) t) := by
  rw [chart, run_ofPt, run_comp]

@[simp] lemma run_chart_pair (i : G ⟶ H) (σ : X ⟶ H.alg) (x : X.pt s) (y : G.alg.pt s) :
    H.run (chart i σ) (SFT.pairPt x y) = H.run σ x + i.pt _ ((G.rawEquiv _).symm y) := by
  rw [run_chart]; simp [run]

@[simp] lemma chart_pair (i : G ⟶ H) (σ : X ⟶ H.alg) (x : X.pt s) (y : G.alg.pt s) :
    (chart i σ).pt (SFT.pairPt x y) =
      H.rawEquiv _ (H.run σ x + i.pt _ ((G.rawEquiv _).symm y)) := by
  rw [← raw_run, run_chart_pair]

variable {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p)
include h

/-- A section gives a trivialization. -/
lemma chart_pb {j : X ⟶ K.alg} {σ : X ⟶ H.alg} (w : σ ≫ p.alg = j) :
    IsPullback (chart i σ) (SFT.fst _ _) p.alg j := by
  subst j
  refine IsPullback.of_sftPt ?_ ?_ ?_
  · apply K.run_ext
    intro R _ s z
    rw [run_comp_alg, run_chart, map_add, h.zero_pt, add_zero]
    rw [run_comp, run_comp_alg]
  · intro R _ s z z' e e'
    have a : H.run (chart i σ) z = H.run (chart i σ) z' := by simp [run,e]
    simp only [run_chart, e', add_right_inj] at a
    have b := (G.rawEquiv s).symm.injective (h.inj s a)
    rw [← SFT.pairPt_fst_snd z, e', b, SFT.pairPt_fst_snd]
  · intro R _ s y x e
    obtain ⟨y,rfl⟩ := (H.rawEquiv s).surjective y
    have e' : p.pt _ y = p.pt _ (H.run σ x) := by
      simpa [symm_rawEquiv_pt] using e
    obtain ⟨g,hg⟩ := (h.exact s (y - H.run σ x)).mp (by simp [e'])
    refine ⟨SFT.pairPt x (G.rawEquiv _ g), by simp [hg], by simp⟩

lemma chart_pb_hom {j : X ⟶ K.alg} {σ : X ⟶ H.alg} (w : σ ≫ p.alg = j) :
    IsPullback (chart i σ).hom (SFT.fst _ _).hom p.alg.hom j.hom :=
  SFT.isPullback_hom (h.chart_pb w)

variable [IsLocallyNoetherian S]

lemma exists_section_over (j : X ⟶ K.alg) (x : X.X) :
    ∃ U : X.X.Opens, x ∈ U ∧
      ∃ σ : X.openSub U ⟶ H.alg, σ ≫ p.alg = X.openImm U ≫ j := by
  let z : X.pt _ := ⟨X.X.ptOs x,rfl⟩
  obtain ⟨y,hy⟩ := h.surj _ (K.run j z)
  have w : y.val.hom ≫ p.alg.hom = X.X.fromSpecStalk x ≫ j.hom :=
    congrArg Scheme.pt.hom (show p.alg.hom.pt y.val = j.hom.pt z.val by
      rw [alg_val, hy, val_run])
  obtain ⟨U,hx,f,-,hf⟩ := spread_out_of_isGermInjective' _ _ _ w
  refine ⟨U,hx,⟨f,?_⟩,SFT.Hom.ext hf⟩
  rw [← p.alg.over, ← Category.assoc, hf, Category.assoc, j.over]

/-- Zariski local sections of the projection. -/
lemma exists_section (x : K.alg.X) :
    ∃ U : K.alg.X.Opens, x ∈ U ∧
      ∃ σ : K.alg.openSub U ⟶ H.alg, σ ≫ p.alg = K.alg.openImm U := by
  simpa using h.exists_section_over (𝟙 _) x

variable {U : K.alg.X.Opens} {σ : K.alg.openSub U ⟶ H.alg}
  (w : σ ≫ p.alg = K.alg.openImm U)

/-- Trivialization over an open with a section. -/
def chartIso :
    H.alg.openSub (p.alg.hom ⁻¹ᵁ U) ≅ (K.alg.openSub U).prod G.alg :=
  (SFT.isPullback_of_hom (p.alg.isPullback_openSub U).flip).isoIsPullback _ _ (h.chart_pb w)

@[reassoc (attr := simp)] lemma chartIso_chart :
    (h.chartIso w).hom ≫ chart i σ = H.alg.openImm _ :=
  IsPullback.isoIsPullback_hom_fst ..

@[reassoc (attr := simp)] lemma chartIso_fst :
    (h.chartIso w).hom ≫ SFT.fst _ _ = p.alg.openSub _ U le_rfl :=
  IsPullback.isoIsPullback_hom_snd ..

@[reassoc (attr := simp)] lemma chartIso_inv_imm :
    (h.chartIso w).inv ≫ H.alg.openImm _ = chart i σ :=
  IsPullback.isoIsPullback_inv_fst ..

@[reassoc (attr := simp)] lemma chartIso_inv_openSub :
    (h.chartIso w).inv ≫ p.alg.openSub _ U le_rfl = SFT.fst _ _ :=
  IsPullback.isoIsPullback_inv_snd ..

/-- Fiber coordinate over this open. -/
def fiberCoord : H.alg.openSub (p.alg.hom ⁻¹ᵁ U) ⟶ G.alg :=
  (h.chartIso w).hom ≫ SFT.snd _ _

lemma add_fiberCoord (y : (H.alg.openSub (p.alg.hom ⁻¹ᵁ U)).pt s) :
    H.run σ ((p.alg.openSub _ U le_rfl).pt y) +
      i.pt _ (G.run (h.fiberCoord w) y) = H.run (H.alg.openImm _) y := by
  rw [← h.chartIso_chart w, run_comp, run_chart, fiberCoord, run_comp,
    ← SFT.pt_comp, h.chartIso_fst]

end Extension

end OAI.NumberTheory.Transcendence.AGp

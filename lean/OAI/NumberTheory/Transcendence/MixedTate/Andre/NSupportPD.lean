module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPD
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSupport
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD
public import OAI.NumberTheory.Transcendence.Geo.PD.CompactPair
public import OAI.NumberTheory.Transcendence.Geo.PD.An

/-! # A class supported on Z is a functional factoring through restriction to Z -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open TopologicalSpace AlgebraicGeometry.SFT

variable {X : SP} {Z : Closeds X.alg.X} {i j : ℤ}

variable {D U : SchFT qbar}

lemma dim_open (f : U ⟶ X.alg) [Etale f.hom] (x : U.X) : U.π.rdim x = X.dim := by
  rw [← f.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add, X.rdim]

lemma open_hol (f : U ⟶ D) [Etale f.hom] (x : U.pt qc) : Analytic.HolIsoAt (f.an qc) x :=
  f.hom.holIsoAt_an f.over x

lemma pdPair {b : D ⟶ X.alg} {u : U ⟶ X.alg} (h : TruePair b u) :
    PDPair b u X.dim :=
  have := h.openImm
  ⟨h, IsProjective.isProper _, by rw [← u.over]; infer_instance, dim_open u⟩

lemma pureDim (X : SP) : Analytic.PureDim X.pt X.dim :=
  fun x => X.rdim _ ▸ X.alg.π.hasDim_an x

variable [AnRegular] [Kit] [Poincare]

lemma supported_iff (b : D ⟶ X.alg) [IsClosedImmersion b.hom] (r : Set.range b.hom = Z)
    (h : i+j = 2 * X.dim) (x : X.H ℚ i) :
    Supported Z x ↔ ∀ y, pullH ℚ (b.an qc) j y = 0 → pair X h x y = 0 := by
  have hp : TruePair b (X.alg.complImm Z) :=
    ⟨inferInstance, inferInstance, by
      rw [r, complImm, openImm_hom, Scheme.Opens.range_ι]; rfl⟩
  have p := (pdPair hp).compactPair qc
  have := Kit.path X
  have := p.compact
  have tr_inj := (compactTrace_bijective ℚ (X.alg.bettiRegular qc) (pureDim X)).injective
  constructor
  · intro hx y hy
    obtain ⟨v,rfl⟩ := (exact_πH_pullH ℚ _ _ _).mp hy
    rw [pair_apply, LinearEquiv.map_eq_zero_iff]
    apply tr_inj
    rw [map_zero, ← p.dualPair_pullH (pureDim X) (open_hol _), hx, map_zero]; rfl
  · intro hx
    apply (p.isInverse ℚ (Kit.finite X) (D.mvFinite qc) h).bijective_left.injective
    rw [map_zero]
    refine LinearMap.ext (fun v => ?_)
    have e := hx _ (pullH_πH ℚ _ v)
    rw [pair_apply, LinearEquiv.map_eq_zero_iff] at e
    rw [p.dualPair_pullH (pureDim X) (open_hol _), e, map_zero]; rfl

/-- Restriction to Z vanishes in high degrees, dually to low-degree support vanishing. -/
lemma restrict_high [ProbeDetect]
    (b : D ⟶ X.alg) [IsClosedImmersion b.hom] (r : Set.range b.hom = Z)
    (a : ℕ) (hz : X.alg.CodimGE a Z) (h : 2 * X.dim - j < 2*a)
    (y : X.H ℚ j) : pullH ℚ (b.an qc) j y = 0 := by
  apply (LinearMap.ker_eq_bot.mp (Module.eval_ker ℚ _))
  rw [map_zero]
  refine LinearMap.ext (fun ℓ => ?_)
  obtain ⟨x,hx⟩ := (pd X (sub_add_cancel (2 * X.dim : ℤ) j)).surjective (ℓ ∘ₗ pullH _ _ _)
  have e : Supported Z x := by
    apply (supported_iff b r (sub_add_cancel _ _) _).mpr
    intro y hy
    change pd X _ x y = 0
    rw [hx, LinearMap.comp_apply, hy, map_zero]
  obtain ⟨v,rfl⟩ := (exact_πH_pullH ℚ _ _ _).mp e
  have hv : v = 0 := (ProbeDetect.below hz _ ℚ h).allEq ..
  change (ℓ ∘ₗ pullH _ _ _) y = 0
  rw [← hx, hv, map_zero, map_zero]
  rfl

variable {Y E : SchFT qbar}

omit [Kit] in
/-- Top relative classes on a PD pair with connected open are detected by
pulling to a smooth proper model of that open. -/
lemma top_detect {b : D ⟶ X.alg} {u : U ⟶ X.alg}
    {c : E ⟶ Y} {v : U ⟶ Y}
    (h : TruePair b u) (h' : PDPair c v X.dim) [ConnectedSpace (U.pt qc)]
    (f : X.alg ⟶ Y) (g : D ⟶ E)
    (sq : b ≫ f = g ≫ c) (sq' : u ≫ f = v)
    (y : cohom ℚ (Y.pt qc) (2 * X.dim))
    (hy : pullH ℚ (c.an qc) _ y = 0)
    (zero : pullH ℚ (f.an qc) _ y = 0) :
    y = 0 := by
  have := h.openImm
  have p := (pdPair h).compactPair qc
  have p' := h'.compactPair qc
  obtain ⟨z,rfl⟩ := (exact_πH_pullH ℚ _ _ _).mp hy
  suffices z = 0 by rw [this, map_zero]
  apply (p'.traceMap_bijective ℚ).injective
  rw [map_zero, ← p.traceMap_relPullH p' _ _ (an_comm qc sq)
    (.id _) (by rw [ContinuousMap.comp_id, ← SFT.comp_an, sq'])
    bijective_id (fun _ => Analytic.HolIsoAt.id),
    ← p.compactTrace_πH (pureDim X) (open_hol _),
    πH_relPullH, zero, map_zero]

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

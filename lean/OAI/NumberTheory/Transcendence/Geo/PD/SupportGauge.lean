module

public import OAI.NumberTheory.Transcendence.Geo.PD.Perfect
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.PD.An

/-! # Gauges and Poincaré duality -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.BaseGauge

open SFT Cell Betti

variable [AnRegular] [Poincare] [KunB] [HBFinite]
  {K : Type} [Field K] {s : K →+* ℂ} {g : BaseGauge s} (hg : g.chi ≠ 0)
  {D X U : SchFT K} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}
  (p : PDPair b j d)
  {i k n : ℤ}

include hg p

lemma act_single_bijective (i : ℤ) : Bijective (g.act (single U) i) :=
  g.actB_bijective_iff.mp ((g.pd_of_diagonalB p (pow_ne_zero _ hg)
    (g.actB_diagonalB p) (add_sub_cancel i (2*d))).1)

lemma act_pair_bijective (k : ℤ) : Bijective (g.act (pair b) k) :=
  g.actB_bijective_iff.mp ((g.pd_of_diagonalB p (pow_ne_zero _ hg)
    (g.actB_diagonalB p) (sub_add_cancel (2*d : ℤ) k)).2.1)

lemma ordinary_bijective (i : ℤ) : Bijective (g.ordinary U i) :=
  g.ordinary_bijective_iff.mpr (act_single_bijective hg p _)

lemma relative_bijective (k : ℤ) : Bijective (g.relative b k) :=
  g.relative_bijective_iff.mpr (act_pair_bijective hg p _)

lemma dualPairB_actB (h : i+k=2*d) (x y) :
    dualPairB (Sp.pt s) ℂ b j d h (g.actB _ _ x) (g.actB _ _ y) =
      g.chi ^ d * dualPairB (Sp.pt s) ℂ b j d h x y :=
  (g.pd_of_diagonalB p (pow_ne_zero _ hg) (g.actB_diagonalB p) h).2.2 x y

local notation "s'" => Sp.pt s

lemma dualPair_act (h : i+k=2*d) (x y) :
    dualPair (b.an s') (j.an s') d h (g.ordinary U i x) (g.relative b k y) =
      g.chi ^ d * dualPair (b.an s') (j.an s') d h x y := by
  obtain ⟨x,rfl⟩ := (singleB s' ℂ i U).surjective x
  obtain ⟨y,rfl⟩ := (pairB s' ℂ k b).surjective y
  rw [ordinary_singleB, relative_pairB]
  exact dualPairB_actB hg p h x y

lemma traceMap_relative (y) :
    traceMap ℂ (b.an s') (j.an s') d (g.relative b _ y) =
      g.chi ^ d * traceMap ℂ (b.an s') (j.an s') d y := by
  simpa only [dualPair_apply, ordinary_const, (p.compactPair s').supportCup_one]
    using dualPair_act hg p (zero_add (2*d : ℤ)) (constClass _ 1) y

lemma relative_supportCup (h : i+k=n) (x y) :
    g.relative b n (supportCup (b.an s') (j.an s') h x y) =
      supportCup (b.an s') (j.an s') h (g.ordinary U i x) (g.relative b k y) := by
  let a : ℤ := 2*d - n
  have e : a+n=2*d := by dsimp [a]; omega
  have e' : a+i+k=2*d := by omega
  have c := p.compactPair s'
  apply (c.isInverse ℂ (X.mvFinite s') (D.mvFinite s') e).bijective_right.injective
  apply LinearMap.ext; intro z
  obtain ⟨z,rfl⟩ := (ordinary_bijective hg p a).surjective z
  rw [LinearMap.flip_apply, LinearMap.flip_apply, dualPair_act hg p, dualPair_apply,
    dualPair_apply, ← c.supportCup_assoc rfl h e', ← c.supportCup_assoc rfl h e',
    ← ordinary_cup]
  exact (dualPair_act hg p e' (cupH rfl z x) y).symm

omit p

lemma compactTrace_ordinary [IsProper X.π] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = d) (x) :
    compactTrace ℂ (X.pt s') d (g.ordinary X _ x) =
      g.chi ^ d * compactTrace ℂ (X.pt s') d x := by
  obtain ⟨D,b,h⟩ := exists_truePair (𝟙 X)
  have p := h.of_proper hd
  have c := p.compactPair s'
  have hi : ∀ x, Analytic.HolIsoAt (SFT.Hom.an (𝟙 X) s') x := by
    rw [id_an]
    exact fun _ => .id
  obtain ⟨x,rfl⟩ := (h.πH_bijective_id s' ℂ _).surjective x
  rw [ordinary_π, c.compactTrace_πH c.dim hi, c.compactTrace_πH c.dim hi,
    traceMap_relative hg p]

lemma ordinary_top [IsProper X.π] [Smooth X.π] (hd : ∀ x, X.π.rdim x = d)
    [ConnectedSpace (X.pt s')] (x) :
    g.ordinary X (2*d) x = g.chi ^ d • x := by
  have : CompactSpace (X.pt s') := X.π.compactSpace_an s'
  have dim : Analytic.PureDim (X.pt s') d := fun x => hd _ ▸ X.π.hasDim_an x
  apply (compactTrace_bijective ℂ (X.bettiRegular s') dim).injective
  rw [compactTrace_ordinary hg hd, map_smul, smul_eq_mul]

end OAI.NumberTheory.Transcendence.BaseGauge

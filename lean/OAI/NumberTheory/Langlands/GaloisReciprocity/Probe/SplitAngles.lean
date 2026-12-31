module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.AngleCuts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dial

/-!
# Sharp angle recovery on split imaginary quadratic fields
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup Grid

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime]

variable (e : ClosureHom ℚ F) (ι : QpBar ℓ ≃+* ℂ) (τ : F →+* QpBar ℓ)

def Profile (m : Multiset ℤ) (A : Multiset (ℤ × ℂ)) : Prop :=
  ∃ X : FRep (QpBar ℓ) (AbsGal F), Cool ι X ∧ X.ht τ = m ∧
    (aut K e ι X).archWeights (ι.toRingHom.comp τ) = A

variable {K e ι} [GeoAPI] [LiftAPI K] [SatakeAPI K]
  [WeightConjugation] [ArchAPI K] [FaceBound K] [Lines K]

lemma angleTests (g : Ground K e ι) (h : ImagQuad F) :
    AngleTests (Profile K e ι τ) where
  card := by
    rintro _ _ ⟨X,hx,rfl,rfl⟩
    rw [Param.card_archWeights, g.dim hx, hx.geom.ht_card]
  pure := by
    rintro _ _ ⟨X,hx,rfl,rfl⟩
    exact (Param.unitary_iff_arch _ _).mp (g.unitary hx)
  zero := by
    refine ⟨0, Cool.zero, FRep.ht_zero _, ?_⟩
    rw [← Multiset.card_eq_zero, Param.card_archWeights, g.dim Cool.zero, FRep.dim_zero]
  add := by
    rintro _ _ _ _ ⟨X,hx,rfl,rfl⟩ ⟨Y,hy,rfl,rfl⟩
    refine ⟨_, hx.prod hy, hx.geom.ht_prod hy.geom τ, ?_⟩
    rw [g.prod hx hy, Param.archWeights_add]
  ref a := by
    obtain ⟨X,d⟩ := exists_dial K h e ι τ a
    exact ⟨X, d.cool, d.ht, d.arch⟩
  compare := by
    rintro _ _ _ k ⟨X,hx,rfl,rfl⟩ ⟨Y,hy,he,rfl⟩ hf
    have f : FaceOff e ι (2*k) X Y :=
      { left := hx
        right := hy
        chord := fun hc => (no_chord h hc).elim
        ht := by
          funext υ
          by_cases hn : τ = υ
          · rw [← hn, he]
          · rw [hx.ht_imag h hn, hy.ht_imag h hn, he]
        interval := fun υ => ⟨k, fun a ha => by
          have := hx.interval h hf υ a ha
          unfold Has at this
          omega⟩ }
    rw [← angle_tensor, ← score_imag h, Param.card_archWeights, Param.card_archWeights,
      g.dim hx, g.dim hy]
    have : X.dim = Y.dim := by rw [← hx.geom.ht_card τ, ← he, hy.geom.ht_card]
    rw [← this, ← sq]
    exact FaceBound.bound g f

variable (K)

set_option backward.isDefEq.respectTransparency.types false in
theorem splitAngles [WeakBase K] : SplitAngles K where
  angles {F _ _} e {ℓ _ ι X} h hx τ := by
    have g := Ground.imag K e ι h
    have t := angleTests τ g h.1
    have r := t.rigid ⟨X,hx,rfl,rfl⟩
    simpa [node] using r

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

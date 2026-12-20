module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Jouanolou
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-!
# Lifting affines in the Jouanolou trick
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}}

namespace LineBundle
variable {ι : Type} [Fintype ι] {s : ι → X.Raw} {L : X.Line}

private lemma partition [IsAffine X] (hs : (1 : X.Line).Generates s) :
    ∃ t : ι → X.Raw, (∀ i, (1 : X.Line).Reg (t i)) ∧ ∑ i, s i * t i = 1 := by
  have hs' (i) : X.RegOn (⊤ : X.Opens) (s i) := fun x _ => (hs.reg i x).scheme
  let a i := (hs' i).sectionOf
  have h : Ideal.span (Set.range a) = ⊤ := by
    apply (isAffineOpen_top X).iSup_basicOpen_eq_self_iff.mp
    apply top_unique
    refine hs.iSup_unitOpen.ge.trans ?_
    refine iSup_le (fun i => le_iSup_of_le ⟨_, i, rfl⟩ ?_)
    change _ ≤ X.basicOpen (hs' i).sectionOf
    rw [← Scheme.RegOn.unitOpen_eq, top_inf_eq]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    ((Ideal.eq_top_iff_one _).mp h)
  refine ⟨fun i => X.rawOf ⊤ (c i), ?_, ?_⟩
  · exact fun i x => (X.regOn_rawOf ⊤ (c i) x trivial).line
  · funext x
    have e := congrArg (X.germOs ⊤ x trivial) hc
    have hg (i) : X.germOs ⊤ x trivial (a i) = s i x := (hs' i).germOs_sectionOf x trivial
    simp only [smul_eq_mul, map_sum, map_mul, hg, map_one] at e
    simpa only [Finset.sum_apply, Pi.mul_apply, X.rawOf_apply _ (show x ∈ (⊤ : X.Opens) from trivial),
      Pi.one_apply, mul_comm] using e

lemma Generates.exists_dual [IsAffine X] (hs : L.Generates s) :
    ∃ t : ι → X.Raw, (∀ i, L⁻¹.Reg (t i)) ∧ ∑ i, s i * t i = 1 := by
  have g : L⁻¹.GloballyGenerated := by
    obtain ⟨n, e⟩ := (isAmple_one.eventually_globallyGenerated_mul (X := X) L⁻¹).exists
    simpa using e
  obtain ⟨κ, _, t, ht⟩ := g.exists_generates
  let := Fintype.ofFinite κ
  have both := hs.mul ht
  rw [mul_inv_cancel] at both
  obtain ⟨c, reg, h⟩ := partition both
  refine ⟨fun i => ∑ j, t j * c (i,j), fun i => reg_sum ?_, ?_⟩
  · intro j _
    simpa only [mul_one] using (ht.reg j).mul (reg (i,j))
  · simpa only [Finset.mul_sum, Fintype.sum_prod_type, mul_assoc] using h

lemma SplitsUniversal.lift_of_affine {Y Z : Scheme.{0}} {p : Y ⟶ X} {t : ι → Y.Raw}
    (h : L.SplitsUniversal s p t) (hs : L.Generates s)
    [IsAffine Z] (q : Z ⟶ X) :
    ∃ a : Z ⟶ Y, a ≫ p = q := by
  obtain ⟨u, hu, e⟩ := (hs.pull q).exists_dual
  obtain ⟨a, e, -⟩ := h.lift q u ⟨hu,e⟩
  exact ⟨a,e⟩

end LineBundle

namespace PeriodRelations.LocalMotives

/-- Zariski-locally trivial with affine space fibers. -/
@[expose] def IsAffineBundle {Y : Scheme.{0}} (p : Y ⟶ X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (n : ℕ)
    (a : (p ⁻¹ᵁ U).toScheme ≅ 𝔸(Fin n; U.toScheme)),
      a.hom ≫ 𝔸(Fin n; U.toScheme) ↘ U.toScheme = p ∣_ U

lemma exists_space {L : X.Line} (h : L.IsAmple) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsAffine Y ∧ Smooth p ∧ IsAffineBundle p ∧
      ∀ (Z : Scheme.{0}) [IsAffine Z] (f : Z ⟶ X), ∃ g : Z ⟶ Y, g ≫ p = f := by
  -- As in `IsAmple.jouanolou`
  obtain ⟨_, _, σ, _, s, hs, ha⟩ := h.exists_generates
  let := Fintype.ofFinite σ
  obtain ⟨Y,p,_,hp⟩ := LineBundle.exists_splitsUniversal hs.reg
  refine ⟨Y, p, hp.isAffine hs.reg ha, ?_, fun x => ?_, fun _ _ => hp.lift_of_affine hs⟩
  · let : IsZariskiLocalAtTarget (@Smooth.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{0}) (Q := RingHom.Smooth)
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth) _ hs.iSup_unitOpen fun i => ?_
    obtain ⟨_, e⟩ := hp.restrict hs.reg i
    rw [← e]
    infer_instance
  · obtain ⟨i, hi⟩ := hs.exists_mem_unitOpen x
    exact ⟨_, hi, _, hp.restrict hs.reg i⟩

end PeriodRelations.LocalMotives
end OAI.NumberTheory.Transcendence

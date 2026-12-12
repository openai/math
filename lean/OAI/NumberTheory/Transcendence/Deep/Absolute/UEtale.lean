module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Universal
public import OAI.NumberTheory.Transcendence.Deep.Absolute.TrayEtale

/-! Invariance of U under formally étale change of basic tray base. -/

public section

namespace OAI.NumberTheory.Transcendence.Tray.U

lemma isIso_etale
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyEtale R S]
    {L : ℕ∞} (hL : L ≠ ⊤)
    {P : PLRing} {f : (basic R).res.Hom P} {g : (basic S).res.Hom P}
    (h : f = g.comp (basicMap (algebraMap R S)).res)
    (φ : ((basic R).U L f).Hom ((basic S).U L g))
    (hb : φ.comp (base L f) = (base L g).comp (basicMap (algebraMap R S)))
    (hr : φ.res.comp (residue L f) = residue L g)
    (hx : ∀ a, φ.f0 (x L f a) = x L g a)
    (hm : ∀ n, φ.map (m L f n) = m L g n) :
    φ.IsIso := by
  obtain ⟨b,hb₁,hb₂⟩ := basicEtale_lift ((level L f).isNilpotent_J hL)
    (base L f) ((residue L f).comp g) (by rw [PLRing.Hom.comp_assoc, ← h, comm])
  let d : UData g ((basic R).U L f) :=
    { base := b, residue := residue L f, comm := hb₂.symm
      x := x L f, m := m L f, red_x := red_x L f, red_m := red_m L f }
  let ψ := lift d (level L f)
  have eb : ψ.comp (base L g) = b := lift_base d _
  refine Hom.isIso (σ := ψ) (ext ?_ (fun a => ?_) (fun n => ?_))
    (ext ?_ (fun a => ?_) (fun n => ?_))
  · rw [Hom.comp_assoc, hb, ← Hom.comp_assoc, eb, hb₁, Hom.id_comp]
  · exact (congrArg ψ.f0 (hx a)).trans (lift_x d _ a)
  · exact (congrArg ψ.map (hm n)).trans (lift_m d _ n)
  · rw [Hom.comp_assoc, eb, Hom.id_comp]
    apply basicEtale_ext R ((level L g).isNilpotent_J hL)
    · rw [Hom.comp_assoc, hb₁, hb]
    · rw [Hom.comp_res, hb₂, ← PLRing.Hom.comp_assoc, hr, comm]
  · exact (congrArg φ.f0 (lift_x d _ a)).trans (hx a)
  · exact (congrArg φ.map (lift_m d _ n)).trans (hm n)

end OAI.NumberTheory.Transcendence.Tray.U

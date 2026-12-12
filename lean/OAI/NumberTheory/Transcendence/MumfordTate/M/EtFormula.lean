module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EtReady
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers

/-! # Compatibility with the étale representation -/

public section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open MeasureET Arith.Local Betti

lemma Stage.change_comp (S : Stage)
    {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ D]
    {x : A} {y : B} {z : D} {f : A →+* B} {g : B →+* D} {h : A →+* D}
    (e : g.comp f = h) (hf : f x = y) (hg : g y = z) (hh : h x = z) :
    (S.change g hg).comp' (S.change f hf) _
      (show Sp.map g ≫ Sp.map f = Sp.map h by rw [← e, Sp.map_comp])
      = S.change h hh := by
  subst h
  exact S.change_change ..

namespace Setup

variable [StiffGeometry] [ArtinKit] {S : Setup}
    {K : TraceKit S.base.line S.a} {T : BaseTransport S.toStage S.indices K}
    (ha : ArchComp S T)

include ha

lemma etTrans (ℓ : ℕ) [Fact ℓ.Prime] (σ : GQ) :
    (S.atPt S.a).etTrans ℓ σ S.b S.b =
      GeneralLinearGroup.map (qPr ℓ) (T.rhoC (K.sectionGal σ)) := by
  apply Units.ext
  rw [← T.basis_gal]
  let f := S.change (algebraMap ℚ qbar) (show algebraMap ℚ qbar S.a = K.base.x from rfl)
  let v := TracePt.gal K.ha σ
  have hv : v.f.comp (algebraMap ℚ qbar) = algebraMap ℚ qbar := Subsingleton.elim ..
  have ht : (Sp.map (algebraMap ℚ qbar)).pt Cell.qbarPt = Sp.pt (algebraMap ℚ ℂ) :=
    Geo.hol_pt_comp (Subsingleton.elim ..)
  have e := Cell.expresses_etTrans_two f f ℓ (σ := σ) ht ht (S.change _ v.map_x) _
    (S.change_comp hv _ _ _) S.b S.b
  have lift (j) : f.etLift ℓ S.r ht (S.b j) = T.basis ℓ K.start j := by
    rw [Cell.Along.etLift_apply, ha.basis_start S.basedQbar]
    congr 1
    have := S.change_atBasis S.based S.basedQbar _ rfl ht (.refl _) j
    rw [S.atBasis_refl] at this
    exact this
  simp_rw [lift] at e
  exact e.unique (Expresses.toMatrix ..) (T.basis ..).linearIndependent

lemma map_etTrans (ℓ : Nat.Primes) (σ : GQ) :
    GeneralLinearGroup.map (stdEmb ℓ) ((S.atPt S.a).etTrans ℓ σ S.b S.b) =
      GeneralLinearGroup.map (ZHat.std ℓ) (T.rhoC (K.sectionGal σ)) := by
  rw [etTrans ha]
  rfl

lemma accompanies (D : FlagData S.P K T.rhoC) :
    S.Accompanies D.rho := by
  intro ℓ σ g hg
  rw [univ_T, hg, map_etTrans ha, (D.flag _).shadow_map, (D.flag _).shadow_eq,
    realize_apply, D.rho_section]

lemma etFlag (h : S.Stable)
    (hg : ∀ (ℓ : Nat.Primes) (σ : GQ), ∃ g, S.universal.T g =
      GeneralLinearGroup.map (stdEmb ℓ) ((S.atPt S.a).etTrans ℓ σ S.b S.b))
    (σ : GQ) :
    IsFlag (T.rhoC (K.sectionGal σ)).val := by
  apply IsFlag.of_maps ZHat.std
    (fun _ e => ZHat.eq_of_std (fun ℓ => (e ℓ).trans (map_zero _).symm))
  intro ℓ
  change IsFlag (GeneralLinearGroup.map (ZHat.std ℓ) _).val
  obtain ⟨g,e⟩ := hg ℓ σ
  rw [← map_etTrans ha, ← e]
  exact h.casts.T g

end Setup

theorem etReady [ArtinKit] (h : EtTransport)
    (hg : ∀ (S : Setup) (ℓ : Nat.Primes) (σ : GQ), ∃ g, S.universal.T g =
      GeneralLinearGroup.map (stdEmb ℓ) ((S.atPt S.a).etTrans ℓ σ S.b S.b)) :
    EtReady := by
  intro _ S p w τ r
  obtain ⟨K,T,ha,H⟩ := h S w.toPrepared p w.fortified r.H
  obtain ⟨D,hD⟩ := H (Setup.etFlag ha w.stable (hg S))
  exact ⟨⟨K,T,ha,D,hD,Setup.accompanies ha D⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M

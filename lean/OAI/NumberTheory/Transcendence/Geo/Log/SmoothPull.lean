module

public import OAI.NumberTheory.Transcendence.Geo.Katz.LogConn
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent

/-!
# The dual of the map on differentials for strict smooth maps

For a strict smooth map, one can lift logarithmic tangent vectors.
In particular a nowhere vanishing 1-form on the base remains nowhere
vanishing on the total space.
-/

public section
noncomputable section

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable {r : R →+* A} {f : A →+* B} {b : B →+* C}

namespace OAI.NumberTheory.Transcendence.Diff

private lemma tangent_lift (hf : f.FormallySmooth) (v : r.Tangent (b.comp f)) :
    ∃ w : (f.comp r).Tangent b, ∀ x, w (f x) = v x := by
  obtain ⟨g,hg,e⟩ := hf.lift (p := DualNumber.red C)
    DualNumber.red_surjective DualNumber.red_nilpotent
    v.red_comp_dualHom
  obtain ⟨w,rfl⟩ := RingHom.Tangent.exists_dualHom (f := f.comp r) g hg
    (by rw [← RingHom.comp_assoc, e, v.dualHom_comp, RingHom.comp_assoc])
  exact ⟨w, fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e x)⟩

variable {P : Prelog R} {Q : Prelog A} {S : Prelog B}
variable {ρ : P.Hom Q r} {φ : Q.Hom S f}

lemma lift_strict {s : R →+* B} (hs : f.comp r = s)
    (h : (rel ρ).Allows (rel ((φ.comp ρ).ofEq hs)) φ)
    (st : φ.IsStrict) (hf : f.FormallySmooth)
    (l : (rel ρ).Omega →ₛₗ[b.comp f] C) :
    ∃ L : (rel ((φ.comp ρ).ofEq hs)).Omega →ₛₗ[b] C, ∀ x, L (h.omegaMap x) = l x := by
  subst s
  change (rel ρ).Allows (rel (φ.comp ρ)) φ at h
  have d := (rel ρ).isDeriv.map l
  let v : r.Tangent (b.comp f) :=
    .mk (fun x => l ((rel ρ).dx x)) d.add d.mul (fun x => d.const ⟨x,rfl⟩)
  obtain ⟨w,e⟩ := tangent_lift hf v
  have D : (rel (φ.comp ρ)).IsOrd b w :=
    ⟨map_add w, w.leibniz, by rintro _ ⟨x,rfl⟩; exact w.base x, False.elim⟩
  have p : LogPart Q (b.comp f) (fun x => w (f x)) (fun x => l ((rel ρ).dlog x)) :=
    (funext e).symm ▸ d.logPart
  obtain ⟨τ,hτ,eτ⟩ := D.exists_logPart st p
  have D' := D.combine hτ (by rintro _ ⟨x,rfl⟩; exact (eτ _).trans (d.logConst ⟨x,rfl⟩))
  have : RingHomCompTriple f b (b.comp f) := ⟨rfl⟩
  have H : D'.lift.comp h.omegaMap = l :=
    omega_ext (by simpa [v] using e) (by simpa using eτ)
  exact ⟨D'.lift, DFunLike.congr_fun H⟩

end OAI.NumberTheory.Transcendence.Diff

namespace OAI.NumberTheory.Transcendence.LogFam

open CategoryTheory AlgebraicGeometry

variable {S T : LogSch} (Y : LogFam S) (p : S ⟶ T)

lemma unimodularAt_strict (w : p.OneForm)
    (t : Y.X) (st : (Y.π.log.stalk t).IsStrict) (sm : Y.π.hom.SmoothAt t)
    (hw : ∃ v : (p.family.diff.stalk (Y.π.hom t)).Omega →ₗ[S.X.Os (Y.π.hom t)]
      S.X.Os (Y.π.hom t), v (w (Y.π.hom t) ()) = 1) :
    ∃ v : ((Y.absDiff p).stalk t).Omega →ₗ[Y.X.Os t] Y.X.Os t,
      v (Y.baseForm p w t ()) = 1 := by
  obtain ⟨v,hv⟩ := hw
  let f := Y.π.hom.mapOs t
  let l : (p.family.diff.stalk (Y.π.hom t)).Omega →ₛₗ[f] Y.X.Os t :=
    { toFun := fun x => f (v x)
      map_add' := by simp
      map_smul' := by simp }
  obtain ⟨L,hL⟩ := Diff.lift_strict (ρ := p.log.stalk (Y.π.hom t))
    (φ := Y.π.log.stalk t) (b := .id _)
    (Y.π.hom.comp_mapOs p.hom t).symm (Y.allows_base p t) st sm.formal l
  exact ⟨L,(hL (w (Y.π.hom t) ())).trans (show f (v _) = 1 by rw [hv, map_one])⟩

lemma unimodular_strict (w : p.OneForm) (st : Y.π.IsStrict) (sm : ∀ t, Y.π.hom.SmoothAt t)
    (hw : ∀ x, ∃ v : (p.family.diff.stalk x).Omega →ₗ[S.X.Os x]
      S.X.Os x, v (w x ()) = 1) :
    Y.Unimodular p w :=
  fun t => Y.unimodularAt_strict p w t (st t) (sm t) (hw _)

end OAI.NumberTheory.Transcendence.LogFam

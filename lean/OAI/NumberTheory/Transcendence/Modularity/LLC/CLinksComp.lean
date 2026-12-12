module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CLinks
public import OAI.NumberTheory.Transcendence.Modularity.EC.DegreeComp

/-! Composition of links. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

variable {l m n : Lvl} {g h : GLAd} {R : Type} [CommRing R]
variable {α α' : Mark n R} {β β' : Mark m R} {γ : Mark l R}
variable {φ : α.E.Hom β.E} {ψ : β.E.Hom γ.E} {hg : Scaled m n g} {hh : Scaled l m h}

namespace Links

lemma mul (H : Links α β hg φ) (J : Links β γ hh ψ) :
    Links α γ (hg.mul hh) (ψ.comp φ) :=
  ⟨H.toBasicLinks.mul J.toBasicLinks,
    by rw [hg.degree_mul hh, mul_comm]; exact J.hasDegree.comp H.hasDegree⟩

lemma comp (J : Links β γ hh ψ) (H : Links α β hg φ) :
    Links α γ (hg.mul hh) (ψ.comp φ) :=
  H.mul J

lemma of_mul_left [Nontrivial R]
    (H : Links α β hg φ) (hs : Function.Surjective φ.pt)
    (J : Links α γ (hg.mul hh) (ψ.comp φ)) {d} (hd : ψ.HasDegree d) :
    Links β γ hh ψ := by
  refine ⟨H.toBasicLinks.of_mul_left hs J.toBasicLinks, ?_⟩
  have e := J.hasDegree.unique (hd.comp H.hasDegree)
  rw [hg.degree_mul hh, mul_comm, mul_left_inj' hg.degree_ne] at e
  rwa [e]

lemma pre (H : Links α β hg φ) (e : α'.Iso α) :
    Links α' β hg (φ.comp e.iso.hom) :=
  (e.links.mul H).congr (one_mul g)

lemma post (H : Links α β hg φ) (e : β.Iso β') :
    Links α β' hg (e.iso.hom.comp φ) :=
  (H.mul e.links).congr (mul_one g)

lemma pre_iff (e : α'.Iso α) :
    Links α' β hg (φ.comp e.iso.hom) ↔ Links α β hg φ := by
  refine ⟨fun H => ?_,fun H => H.pre e⟩
  simpa [EC.Hom.comp_assoc] using H.pre e.symm

lemma post_iff (e : β.Iso β') :
    Links α β' hg (e.iso.hom.comp φ) ↔ Links α β hg φ := by
  refine ⟨fun H => ?_,fun H => H.post e⟩
  simpa [← EC.Hom.comp_assoc] using H.post e.symm

lemma iso (H : Links α β hg φ) (e : α.Iso α') (f : β.Iso β') :
    Links α' β' hg ((f.iso.hom.comp φ).comp e.iso.symm.hom) :=
  (H.post f).pre e.symm

lemma exists_congr (hg : Scaled m n g) (e : α.Iso α') (f : β.Iso β') :
    (∃ φ, Links α β hg φ) ↔ ∃ φ, Links α' β' hg φ :=
  ⟨fun ⟨_,H⟩ => ⟨_, H.iso e f⟩,
    fun ⟨_,H⟩ => ⟨_, H.iso e.symm f.symm⟩⟩

end Links

variable {φ' : α.E.Hom β'.E}

/-- Any target factor of two column-compatible homomorphisms respects markings. -/
lemma ColLink.factor (H : ColLink α β hg φ) (J : ColLink α β' hg φ')
    (f : β.E.Hom β'.E) (e : f.comp φ = φ') :
    ∀ v, f.pt (β.mark v) = β'.mark v := by
  rw [← Mark.equiv_col]
  intro x
  rw [← H, ← EC.Hom.comp_pt,e,J]

lemma ColLink.factor_iso (H : ColLink α β hg φ) (J : ColLink α β' hg φ')
    (iso : ∃ e : β.E.Iso β'.E, e.hom.comp φ = φ') :
    ∃ i : β.Iso β', i.iso.hom.comp φ = φ' :=
  let ⟨e,he⟩ := iso
  ⟨⟨e,H.factor J _ he⟩,he⟩

lemma Models.eq_factor {y y' : (X m).pt R}
    (hy : Models y β) (hy' : Models y' β')
    (H : ColLink α β hg φ) (J : ColLink α β' hg φ')
    (iso : ∃ e : β.E.Iso β'.E, e.hom.comp φ = φ') :
    y = y' :=
  let ⟨i,_⟩ := H.factor_iso J iso
  (hy.eq_iff hy').mpr ⟨i⟩

lemma Models.unique_factor {y : (X m).pt R} {ψ : α.E.Hom β.E}
    (hy : Models y β)
    (H : ColLink α β hg φ) (J : ColLink α β hg ψ)
    (iso : ∃ e : β.E.Iso β.E, e.hom.comp φ = ψ) :
    φ = ψ := by
  obtain ⟨i,rfl⟩ := H.factor_iso J iso
  rw [(hy.subsingleton_iso β).allEq i (.refl β)]
  simp

end OAI.NumberTheory.Transcendence.Modularity.LLC

module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.BaseChange
public import OAI.NumberTheory.Langlands.DG.Gloss.Mono

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

/-! # The gluings are along embeddings -/

open SealCell

attribute [local instance] DG.hasColimits_shape

variable {B : SealBase} {m : Seal.Mode}

theorem Tile.mono {I : Type} (t : Tile I m) : t.incl.Mono := by
  cases t
  · exact marks_mono Invert.marks
  · exact point_mono (K := arrow) true
  · exact Tip.along_mono seqGraph true false
  · exact Tip.along_mono twrGraph false true

theorem mono_tub {T K : Shape} (s : Site T) (h : ∀ i, (s.tile i).Mono) (t : K ⟶ T) :
    (s.tub t).Mono := by
  apply (Gloss.mono_iff _).mpr
  intro D _ z f
  choose g e using fun r : s.Request t =>
    (Gloss.mono_iff _).mp (h r.i) D z (Sigma.ι (fun r : s.Request t => s.A r.i) r ≫ f)
  exact ⟨Sigma.desc g, Sigma.hom_ext _ _ fun r => by
    rw [Site.tub,Sigma.ι_comp_desc_assoc,Category.assoc,Sigma.ι_comp_desc]
    exact e r⟩

theorem site_tub (B : SealBase) (m : Seal.Mode) {K} (t : K ⟶ B.T.bar) :
    ((site B m).tub t).Mono :=
  mono_tub _ Tile.mono t

theorem mono_attach {T : Shape} (s : Site T) (h : ∀ i, (s.tile i).Mono) (X : Over T) :
    (s.toAttach X).left.Mono := by
  apply (Gloss.mono_iff _).mpr
  intro D _ z f
  obtain ⟨g,e⟩ := (Gloss.mono_iff _).mp (mono_tub s h X.hom) D z (s.wall X.hom ≫ f)
  exact ⟨pushout.desc f g e.symm, pushout.inl_desc ..⟩

private lemma mono_comp {K L M : Shape} (f : K ⟶ L) (g : L ⟶ M)
    (i : f.Mono) (j : g.Mono) : (f ≫ g).Mono := by
  apply (Gloss.mono_iff _).mpr
  intro D _ z u
  obtain ⟨v,rfl⟩ := (Gloss.mono_iff _).mp i D z u
  obtain ⟨w,rfl⟩ := (Gloss.mono_iff _).mp j D z v
  exact ⟨_,Category.assoc ..⟩

private lemma mono_iso {K L : Shape} (i : K ≅ L) : i.hom.Mono :=
  (Gloss.mono_iff _).mpr fun _ _ _ f => ⟨_,i.hom_inv_id_assoc f⟩

theorem Leap.mono {X Y : Over B.T.bar} {f : X ⟶ Y} (l : Leap B m f) :
    f.left.Mono := by
  rw [← l.step]
  exact mono_comp _ _ (mono_comp _ _ l.free.1 (mono_attach (site B m) Tile.mono _))
    (mono_iso ((Over.forget _).mapIso l.iso))

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig

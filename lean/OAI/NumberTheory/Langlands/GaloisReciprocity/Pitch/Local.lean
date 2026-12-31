module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SceneGeo

/-!
# Pane-local beams of scenes

Think naturality from mask compatibility. We only require a *functional*
dependence property for cuts. This implies the corresponding property
for flags, hence commutation with all pane-varying operations.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Scene
variable {S : Static} {κ ι : Type}

/-- Pane locality: the output on pane `i` depends only on pane `t i` of input. -/
def Local (X : Scene S κ) (Y : Scene S ι) (t : ι → κ) (b : Beam X.toScreen Y.toScreen) : Prop :=
  ∀ {A} i {x y : X.Cut A}, (X.res (t i)).cut x = (X.res (t i)).cut y →
    (Y.res i).cut (b.cut x) = (Y.res i).cut (b.cut y)


namespace Local
variable {X : Scene S κ} {Y : Scene S ι} {t : ι → κ} {b : Beam X.toScreen Y.toScreen}
  {A B : Alphabet}

lemma of_factors
    (h : ∀ i, ∃ f : Beam (X.pane (t i)) (Y.pane i),
      (Y.res i).comp b = f.comp (X.res (t i))) :
    X.Local Y t b := by
  intro A i x y he
  obtain ⟨f,hf⟩ := h i
  rw [← Beam.cut_comp, ← Beam.cut_comp, hf, Beam.cut_comp, Beam.cut_comp, he]

lemma comp {η : Type} {Z : Scene S η} {u : η → ι} {c : Beam Y.toScreen Z.toScreen}
    (hc : Y.Local Z u c) (hb : X.Local Y t b) :
    X.Local Z (t ∘ u) (c.comp b) :=
  fun i _ _ h => hc i (hb _ h)

lemma flag (hb : X.Local Y t b) (i) {x y : X.Flag A}
    (he : (X.res (t i)).flag x = (X.res (t i)).flag y) :
    (Y.res i).flag (b.flag x) = (Y.res i).flag (b.flag y) := by
  ext s
  simp only [Beam.ge_flag]
  apply hb i
  rw [← Beam.ge_flag, ← Beam.ge_flag, he]

variable [Fintype κ] [Fintype ι]

lemma draw (hb : X.Local Y t b) (hx : X.Sound) (hy : Y.Sound) (f : κ → S.Flag A) :
    b.flag (X.draw f) = Y.draw (f ∘ t) := by
  apply hy.flag_inj
  intro i
  have : (X.res (t i)).flag (X.draw f) = (X.res (t i)).flag (X.play (f (t i))) := by
    rw [hx.res_draw, Beam.flag_play]
  rw [hy.res_draw, hb.flag i this, Beam.flag_play, Beam.flag_play, Function.comp_apply]


lemma route (hb : X.Local Y t b) (hx : X.Sound) (hy : Y.Sound)
    (f : κ → Port A B) (x : X.Flag A) :
    b.flag (X.route f x) = Y.route (f ∘ t) (b.flag x) := by
  apply hy.flag_inj
  intro i
  have : (X.res (t i)).flag (X.route f x) = (X.res (t i)).flag (X.run (f (t i)) x) := by
    rw [hx.res_route, Beam.flag_run]
  rw [hy.res_route, hb.flag i this, Beam.flag_run, Beam.flag_run, Function.comp_apply]

lemma act (hb : X.Local Y t b) (hx : X.Sound) (hy : Y.Sound)
    (f : κ → A.Gate B) (x : X.Flag A) :
    b.flag (X.act f x) = Y.act (f ∘ t) (b.flag x) :=
  hb.route hx hy (fun i => (f i).port) x

end Local
end Scene

variable {K : Sky} {S : Static} {κ ι : Type} {F : Surface K S}

lemma maskScene_local (h : F.SlotLaw)
    {X Y : Shape K} {U : κ → Shape K} {V : ι → Shape K}
    (m : ∀ i, (U i).Mask X) (n : ∀ i, (V i).Mask Y) (p : Y.Starts X)
    (t : ι → κ) (hp : ∀ i, (V i).Starts (U (t i))) :
    (maskScene F X U m).Local (maskScene F Y V n) t (F.crop p) := by
  apply Scene.Local.of_factors
  intro i
  refine ⟨F.crop (hp i),?_⟩
  change (F.crop (n i).starts).comp _ = (F.crop (hp i)).comp (F.crop (m (t i)).starts)
  rw [← h.crop_trans, ← h.crop_trans]

lemma Geo.local_crop (g : Geo) (h : g.F.SlotLaw)
    {X Y : Shape g.K} (p : Y.Starts X) :
    (g.scene X).Local (g.scene Y) id (g.F.crop p) := by
  apply maskScene_local h
  intro i
  filter_upwards [p] with z hz
  by_cases hz' : g.C.tag z = i
  · simpa [Pixel.cell,hz'] using hz
  · simp [Pixel.cell,hz']

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

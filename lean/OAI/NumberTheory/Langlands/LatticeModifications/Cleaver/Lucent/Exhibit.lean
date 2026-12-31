module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Kick
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan

/-! # Edge arithmetic via portrait scans -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT DG _root_.CategoryTheory Filter

variable {I : Type} {M : Machine I} {G : Grove M}
  {A C T D : Type} [SmallCategory A] [SmallCategory T]
  [SmallCategory C] [SmallCategory D] [Preadditive A] [Preadditive C] [Preadditive D]
  {J : Graph}

/-- Raw readings respect arithmetic on the live loci. `i` selects the seed graph. -/
structure Lucent (v : Viewer M) (i : G.graph.Map J) (R : Roll J T A) : Prop where
  eq {a b} (f g : G.graph.edge a b) (t) : Glint G.hedge.st.U v f.shoot g.shoot →
    R.live (i.obj a) t → R.live (i.obj b) t →
    R.stroke (i.map f) t = R.stroke (i.map g) t
  zero {a b} (f : G.graph.edge a b) (t) : Glint G.hedge.st.U v f.shoot 0 →
    R.live (i.obj a) t → R.live (i.obj b) t →
    R.stroke (i.map f) t = 0
  add {a b} (f g k : G.graph.edge a b) (t) : Glint G.hedge.st.U v k.shoot (f.shoot + g.shoot) →
    R.live (i.obj a) t → R.live (i.obj b) t →
    R.stroke (i.map k) t = R.stroke (i.map f) t + R.stroke (i.map g) t
  id {a} (f : G.graph.edge a a) (t) : Glint G.hedge.st.U v f.shoot (.id _ _) →
    R.live (i.obj a) t → R.stroke (i.map f) t = 𝟙 _
  seq {a b c} (f : G.graph.edge a b) (g : G.graph.edge b c) (k : G.graph.edge a c) (t) :
    Glint G.hedge.st.U v k.shoot (f.shoot.seq g.shoot) →
    R.live (i.obj a) t → R.live (i.obj b) t → R.live (i.obj c) t →
    R.stroke (i.map k) t = R.stroke (i.map f) t ≫ R.stroke (i.map g) t

variable {v : Viewer M} {i : G.graph.Map J} {R : Roll J T A}

lemma Lucent.burnished (l : Lucent v i R) {P : Portrait T C D} {F : A ⥤ D} [F.Additive]
    (m : P.Clean) (add : ∀ t, (P.view ⋙ (evaluation T D).obj t).Additive)
    (posi : P.Positive (R.post F)) {x} (draw : P.Draws (R.post F) x) :
    Burnished v (x.pre i) := by
  obtain ⟨p⟩ := draw
  have s := p.scan_good add
  have live (a) : ∀ᶠ t in P.high, R.live (i.obj a) t := posi.live _
  have key {a b} {f g : x.obj a ⟶ x.obj b}
      (h : ∀ᶠ t in P.high, ∃ y, p.scan.sees t f y ∧ p.scan.sees t g y) :
      f = g := by
    apply m.faithful (m.lit posi (p.vertex a)) (m.lit posi (p.vertex b))
    refine h.mono ?_
    rintro t ⟨_, ⟨_, r, hf⟩, _, _, hg⟩
    exact (cancel_mono (p.leg _ _ r).hom).mp (hf.trans hg.symm)
  constructor
  · intro a b f g h
    apply key
    filter_upwards [live a, live b] with t ha hb
    refine ⟨_, s.stroke _ ha hb, ?_⟩
    rw [l.eq f g _ h ha hb]
    exact s.stroke _ ha hb
  · intro a b f h
    apply key
    filter_upwards [live a, live b] with t ha hb
    refine ⟨_, s.stroke _ ha hb, ?_⟩
    rw [l.zero f _ h ha hb]
    exact s.zero ha hb
  · intro a b f g k h
    apply key
    filter_upwards [live a, live b] with t ha hb
    refine ⟨_, s.stroke _ ha hb, ?_⟩
    rw [l.add f g k _ h ha hb]
    exact s.add (s.stroke _ ha hb) (s.stroke _ ha hb)
  · intro a f h
    apply key
    filter_upwards [live a] with t ha
    refine ⟨_, s.stroke _ ha ha, ?_⟩
    rw [l.id f _ h ha]
    exact s.refl ha
  · intro a b c f g k h
    apply key
    filter_upwards [live a, live b, live c] with t ha hb hc
    refine ⟨_, s.stroke _ ha hc, ?_⟩
    rw [l.seq f g k _ h ha hb hc]
    exact s.seq (s.stroke _ ha hb) (s.stroke _ hb hc)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

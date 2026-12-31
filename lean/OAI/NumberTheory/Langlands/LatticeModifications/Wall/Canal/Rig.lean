module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Read

/-!
# Detecting equality on rigs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance
variable {R : Roster} {S S' : Shape R}
  {O : Layer S} {O' : Layer S'} {T : Trait S} {T' : Trait S'}
  {D : Setting R}
  {M : Model O T} {N : Model O' T'} {p : Scan D O.reed} {q : Scan D O'.reed}

variable {A : Ordnance S}

class Probed (A : Ordnance S) : Prop where
  tested (X : A.Rig) : Tested X.M X.r.scan

lemma probed [Clamber S] [ClearSky R] [Quenched R] (b : A.Body) : Probed A where
  tested X := tested X.r (b.day X.cell).good (b.day X.cell).rows

variable [ChartedAPI R.k]

lemma Traces.uniq (u : Tested M p) (v : N.Valid) {c f g}
    (h : Traces M N p q c f) (k : Traces M N p q c g)
    (total : D.Stone → ∀ {b : Bar R} (r : Ray S b), ∃ s, c r s) :
    f = g := by
  refine LinearMap.ext fun e => u ?_
  intro _ r d _ x
  obtain ⟨s,t⟩ := total d r
  obtain ⟨_,y⟩ := here v q s d
  exact (h t x y e).trans (k t x y e).symm

lemma Traces.high {L : Layer S} {X : Model L T} {t : Scan D L.reed}
    {c f g} (h : Traces M N p q c f) (v : M.Valid) (k : Traces X M t p Eq g) :
    Traces X N t q c (g.comp f) :=
  k.trans h v (fun _ _ _ l => ⟨_,rfl,l⟩)

lemma Traces.low {L : Layer S'} {X : Model L T'} {t : Scan D L.reed}
    {c f g} (h : Traces M N p q c f) (v : N.Valid) (k : Traces N X q t Eq g) :
    Traces M X p t c (f.comp g) :=
  h.trans k v (fun _ _ _ l => ⟨_,l,rfl⟩)

lemma same {Y : A.Rig} [Probed A] {q' : Scan A.D O'.reed} (v : N.Valid)
    {c : Current S S'} (total : A.D.Stone → Flows c)
    {f g} (h : Traces Y.M N Y.r.scan q' c.link f)
    (k : Traces Y.M N Y.r.scan q' c.link g) :
    f = g :=
  h.uniq (Probed.tested Y) v k total

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

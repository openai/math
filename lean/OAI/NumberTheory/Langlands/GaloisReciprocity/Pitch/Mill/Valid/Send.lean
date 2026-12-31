module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

/-!
# Port lattice laws at one index
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill

namespace Valid

variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j} (s : o.Valid C)
include s


omit s [R.Coherent] in
lemma profile_pull (o : Mill R E g κ j) (A) (X : Pitch.Box) :
    (((o.view A).physical (wide X)).profile (G := (⊥ : GField).G)).pull 1 =
      (shape g j X).thick := by
  ext; rfl

/-- Spooling isomorphisms. -/
def dIso (A) {v} (h : 0 ≤ v) :
    o.k.Ecut (o.M.r.tile A) v ≃o (o.Q.T A v).Cut :=
  ⟨Equiv.ofBijective _ (s.spools.dry_bij A h), s.spools.dry_le A h _ _⟩

def wIso (A) {v} (h : 0 ≤ v) (p a b) :
    o.k.Acut (o.M.r.tile A) v p (-b) (-a) ≃o
      Sb (E.P.reduce p a b (o.Q.T A v).obj) :=
  ⟨Equiv.ofBijective _ (s.spools.wet_bij A h p a b), s.spools.wet_le A h p a b _ _⟩

lemma slot (hw : X.mass < w) (A) :
    o.Q.dry A (octave j * w)
        (o.k.slot (o.M.r.tile A) _ (shape g j X).thick) = (o.view A).box w (wide X) := by
  rw [← profile_pull o A]
  exact s.spools.dry_slot A (plus hw) _

lemma dry_top (hw : X.mass < w) (A) :
    o.dry w X (⊤ : (day g j X).Cut A) = (o.view A).box w (wide X) := by
  rw [dry,s.deck.read_top (fits g j hw)]
  exact s.slot hw A

variable (hw : X.mass < w)
include hw

lemma dry_sup (x y : (day g j X).Cut A) :
    o.dry w X (x ⊔ y) = o.dry w X x ⊔ o.dry w X y := by
  unfold dry
  rw [s.deck.read_sup_apply]
  exact (s.dIso A (plus hw)).map_sup ..

omit s [R.Coherent] hw in
lemma size (g : Geo) (j) (X : Pitch.Box) :
    (shape g j X).mass = octave j * X.mass := by
  change (physical j X).profile.mass (G := g.K.G) = _
  rw [Box.mass_profile,physical_mass]

lemma dry_rank (x : (day g j X).Cut A) :
    (o.view A).c * rk (o.dry w X x) = X.mass * rk x := by
  unfold dry
  rw [s.spools.dry_rk A (plus hw), s.deck.rk_read (fits g j hw)]
  change (octave j)⁻¹ * (shape g j X).side.mass (g.F.occ x) = _
  rw [← s.sound.len_eq, Surface.len,size]
  field_simp [(octave_pos j).ne']

variable (hp : g.K.good W.p)
include hp

lemma wet_beam (x : (day g j X).Cut A) :
    o.wet w X W ((κ W (physical j X)).beam.cut x) =
    (o.view A).sp w W.p W.a W.b (o.dry w X x) := by
  obtain ⟨f,h⟩ := s.printing hw hp
  rw [h, f.send_beam, s.spools.wet_sp A (plus hw)]
  rfl

lemma wet_top (A) :
    o.wet w X W (⊤ : (night κ j X W).Cut A) =
      (o.view A).sp w W.p W.a W.b ((o.view A).box w (wide X)) := by
  rw [← s.dry_top hw, ← s.wet_beam hw hp, Beam.cut_top]

lemma wet_sup (x y : (night κ j X W).Cut A) :
    o.wet w X W (x ⊔ y) = o.wet w X W x ⊔ o.wet w X W y := by
  obtain ⟨f,h⟩ := s.printing hw hp
  rw [h,h,h,f.send_sup]
  exact (s.wIso A (plus hw) ..).map_sup ..

lemma wet_rank (x : (night κ j X W).Cut A) :
    (o.view A).c * rk (o.wet w X W x) = W.len * X.mass * rk x := by
  obtain ⟨f,h⟩ := s.printing hw hp
  rw [h, s.spools.wet_rk A (plus hw), f.rk_send]
  change (octave j)⁻¹ * (W.len * (shape g j X).mass * rk x) = _
  rw [size]
  field_simp [(octave_pos j).ne']

lemma wet_dist (x y : (night κ j X W).Cut A) :
    (o.view A).c * rdist (o.wet w X W x) (o.wet w X W y) =
    W.len * X.mass * rdist x y := by
  rw [rdist_eq,rdist_eq,← s.wet_sup hw hp]
  have f : o.wet w X W (x ⊓ y) = o.wet w X W x ⊓ o.wet w X W y := by
    obtain ⟨f,h⟩ := s.printing hw hp
    rw [h,h,h,f.send_inf]
    exact (s.wIso A (plus hw) ..).map_inf ..
  rw [← f,mul_sub,s.wet_rank hw hp,s.wet_rank hw hp,mul_sub]


end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Receipt

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open WT Lamp Canal Setting

variable {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ] {E : A.Edition τ}
  [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {i : R.I} {j a : ℕ}
  {Y : A.Rig}

variable {s : Serving E i j Y} {P : A.D.Batch} {K : Finset ℤ} {t : ℤ} {n : P.I × K}

section
variable {l : Years S a A.floor} {d : Dial S σ}
    {x : (daily A d i l).cells} {α}
    {r : (daily A d i l).Recipe j α x} {k : (l.2.1.node i Unit).K}

private lemma carried_visit
    {Z : A.Rig} {w : r.place.Arrow Z.cell}
    {N : Node R.k} {h} {f : GD.Map N.gd Z.M.special.gd h} {y : N.K}
    (c : Carries (f.trans w.special.gdMap) (r.frame.gaze.kPull k) y) :
    Carries f ((r.visit w).gaze.kPull k) y := by
  apply carried (r.visit w).gaze rfl
  have h := (carry r.frame.gaze k).trans c
  exact h

lemma right [ScanAPI R] (body : A.Body)
    {g} {m : r.frame.Matches r.script j k}
    (h : Straight (dew (r.scan (n.2.val+t) (P.plaque n.1))) Y.r.scan g
      (servePiece r m).tray s.y.tray) : Right s r k t n g := by
  intro Z b
  have v := l.2.1.reed_valid i Unit
  constructor
  · intro w hw
    have c := (h.also body v (hw.next b)).rep
    rw [Cell.Arrow.transplant_trans] at c
    exact carried_visit c
  · intro _ _ z _ w e
    exact h.loaded body v (loads_piece r z n m) w b e

end

variable {l : Years T a B.floor} {d : Dial T σ}
    {x : (daily (mate A B) d i l).cells} {α}
    {r : (daily (mate A B) d i l).Recipe j α x} {k : (l.2.1.node i Unit).K}
    {m u : ℕ} {M : Model (.plain S m) A.T} {U : Space R.k} {src : U ⟶ M.space}
    {lens : Arch M (.plain T u) B.T src} {dot : Bows S T} {c : Current S T}
    {f : Chord (mate A B) σ A τ}

lemma left [ScanAPI R] [ChartedAPI R.k] [WK.StackAPI R.k] [ClearSky R]
    (pass : Passage ((mate A B).alcove d) E.chart f c) (b : Backlit A lens dot)
    {z : r.frame.Matches r.script j k}
    (h : Across lens dot c (dew (r.scan (n.2.val+t) (P.plaque n.1))) Y.r.scan f.width
      (servePiece r z).tray s.x.tray) :
    Left s r k t n lens dot c f := by
  intro Z
  constructor
  · intro w hw _ _ _ _ helm
    have o : (servePiece r z).tray.Surface :=
      ⟨_, (l.2.1.reed i Unit).openDry_equivariant.map, Together.refl _⟩
    apply carried_visit
    refine h.port o b ?_ helm
    intro _ _ e j
    apply (l.2.1.reed i Unit).dry_injective
    rw [dry_pick]
    exact hw e j
  · intro _ _ g _ e
    exact h.loaded (E := (mate A B).chamber d) pass (loads_piece r g n z) e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert

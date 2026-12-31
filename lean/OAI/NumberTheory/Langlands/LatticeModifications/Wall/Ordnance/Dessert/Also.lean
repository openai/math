module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Pass

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal

variable {A : Ordnance S} {B : Ordnance T}
  {L : Layer S} {M : Model L A.T} {U : Space R.k} {src : U ⟶ M.space} {n : ℕ}
  {O : Layer T} {O' : Layer S}
  {X : (mate A B).Cell O} {Y : A.Cell O'}
  {σ τ : Type} [Finite σ] [Finite τ]
  {E : (mate A B).Edition σ} {F : A.Edition τ}

variable {P : Arch M (.plain T n) B.T src} {dot : Bows S T} {c : Current S T}
    {p : Scan A.D O.reed} {q : Scan A.D O'.reed}
    {g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    [ChartedAPI R.k]

lemma Across.pushes {s : Tray E X} {t : Tray F Y}
    (h : Across P dot c p q g s t) :
    ∃ w, Traces Y.M X.M q p c.link w ∧ Pushes ⟨g,w⟩ s.script t.script := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,⟨_,d⟩,_,_,_,f⟩,_,e⟩ := h
  exact ⟨_, (f.traces.low (Cell.nice _).toValid (arrow _ d.reads)).high
    (Cell.nice _).toValid (arrow _ e.reads), (d.price.trans f.price).trans e.price⟩

lemma Across.also [Probed A] (flows : A.D.Stone → Flows c)
    {Y' : A.Rig} {s : Tray E X} {t : Tray F Y'.cell}
    (h : Across P dot c p Y'.r.scan g s t)
    {w} (tr : Traces Y'.M X.M Y'.r.scan p c.link w) :
    Pushes ⟨g,w⟩ s.script t.script := by
  obtain ⟨w',tr',m⟩ := h.pushes
  rwa [same X.nice.toValid flows tr tr']

omit [ChartedAPI R.k] in
lemma Straight.also [ScanAPI R] (body : A.Body)
    {r : Reed S} (v : r.Valid)
    {X' : A.Cell r.layer} {Y' : A.Rig} {p' : Scan A.D r} {E' : A.Edition σ}
    {s : Tray E' X'} {t : Tray F Y'.cell}
    (h : Straight (dew p') Y'.r.scan g s t)
    {a : X'.Arrow Y'.cell} (u : Turns p' a) :
    Direct (dew p') Y'.r.scan g a s t := by
  obtain ⟨b,d⟩ := h
  suffices e : a = b from e.symm ▸ d
  apply body.activate_uniq v u
  intro _ _ i k
  rw [← dry_pick p',← d.reads]
  try rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Jolt
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker

/-!
# The peak stock

A second bunker, over the same ordnance as a unary one. Every
unary stage has a lift (port) in the peak stock, by the weighted
projective extension. Vertical geometry transports along refinements.

We state existence in a Prop interface `FortAPI` at sufficiently high
level. No degree theory is part of this interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open scoped Topology
namespace Ordnance

variable {A : Ordnance S} {f : Fan S}
variable {X Y Z : A.PeakBody f} {M N : A.Rig}

namespace PeakBody.Arrow

def refl (X : A.PeakBody f) : X.Arrow X where
  phi := .refl _
  over := rfl
  dir := rfl
  unit := rfl
  reads := .refl _
  xi := by
    change EPicR.pull (Special.Map.refl _).gdMap _ = _
    rw [Special.Map.gd_refl]
    exact EPicR.pull_id X.P.xi

variable (a : X.Arrow Y) (b : Y.Arrow Z)

def trans : X.Arrow Z where
  phi := b.phi.trans a.phi
  over := by
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, a.over, ← Category.assoc, b.over]
    rfl
  dir := by
    change (_ ≫ _) ≫ _ = _
    erw [Category.assoc, a.dir, b.dir]
  unit := by change _ * _ = _; rw [a.unit, b.unit, mul_one]
  reads := b.reads.trans a.reads
  xi := by
    change EPicR.pull (b.phi.special.trans a.phi.special).gdMap _ = _
    rw [Special.Map.gd_trans]
    refine (EPicR.pull_comp b.phi.special.gdMap a.phi.special.gdMap X.P.xi).trans ?_
    rw [a.xi, b.xi]

def transplant : X.farm.Transplant Y.farm := a.phi.transplant

lemma scalar : a.transplant.fee (VDivR.scalar _) = VDivR.scalar _ := by
  rw [transplant, Farm.Map.fee_scalar, a.unit]
  exact one_smul ℕ _

lemma pull_xi : EPicR.pull a.transplant.map X.P.xi = Y.P.xi :=
  a.xi

lemma pull_hrz (w) : EPicR.pull a.transplant.map (X.farm.hrz w) = Y.farm.hrz w :=
  a.phi.pull_hrz X.level w

lemma transplant_refl : (refl X).transplant = .id _ :=
  Farm.Map.transplant_refl

lemma transplant_trans : (a.trans b).transplant = b.transplant.comp a.transplant :=
  b.phi.transplant_trans _

end PeakBody.Arrow

namespace Rig.Dock

def pre (d : N.Dock X) (a : M.Arrow N) : M.Dock X where
  phi := d.phi.trans a.farmMap
  over := by
    change (d.phi.map ≫ a.map.map) ≫ _ = _
    erw [Category.assoc, a.map.over, ← Category.assoc, d.over]
    rfl
  unit := by change _ * a.map.layer.e = _; rw [a.unit, d.unit, mul_one]
  reads := d.reads.trans a.reads

def post (d : M.Dock X) (b : X.Arrow Y) : M.Dock Y where
  phi := b.phi.trans d.phi
  over := by
    change (_ ≫ _) ≫ _ = _
    erw [Category.assoc, d.over, ← Category.assoc, b.over]
    rfl
  unit := by change _ * _ = _; rw [b.unit, d.unit, mul_one]
  reads := b.reads.trans d.reads

def transplant (d : M.Dock X) := d.phi.transplant

lemma scalar (d : M.Dock X) :
    d.transplant.fee (VDivR.scalar _) = VDivR.scalar _ := by
  rw [transplant, Farm.Map.fee_scalar, d.unit]
  exact one_smul ℕ _

lemma pull_hrz (d : M.Dock X) (h : 1 ≤ A.floor) (w) :
    EPicR.pull d.transplant.map (M.farm.hrz w) = X.farm.hrz w :=
  d.phi.pull_hrz (by exact_mod_cast h.trans M.high) w

lemma transplant_pre (d : N.Dock X) (a : M.Arrow N) :
    (d.pre a).transplant = d.transplant.comp a.transplant :=
  d.phi.transplant_trans _

lemma transplant_post (d : M.Dock X) (b : X.Arrow Y) :
    (d.post b).transplant = b.transplant.comp d.transplant :=
  b.phi.transplant_trans _

end Rig.Dock

structure Fort (A : Ordnance S) (f : Fan S) where
  I : Type 1
  X : I → A.PeakBody f
  port : A.Rig → I
  dock (M : A.Rig) : M.Dock (X (port M))

namespace Fort

variable (F : A.Fort f)

def bunker : Bunker S where
  I := F.I
  O i := (F.X i).O
  M i := (F.X i).farm
  depth _ := A.depth
  dim := 2*S.dim
  moves _ _ := Set.range PeakBody.Arrow.transplant

lemma moves {i j} (a : (F.X i).Arrow (F.X j)) :
    a.transplant ∈ F.bunker.moves i j :=
  ⟨a, rfl⟩

lemma below_iff (i j : F.I) :
    F.bunker.Below i j ↔ Nonempty ((F.X i).Arrow (F.X j)) :=
  ⟨fun ⟨_, a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨_, F.moves a⟩⟩

lemma pull_xi {i j t} (h : t ∈ F.bunker.moves i j) :
    EPicR.pull t.map (F.X i).P.xi = (F.X j).P.xi := by
  obtain ⟨a, rfl⟩ := h
  exact a.pull_xi

lemma pull_hrz {i j t} (h : t ∈ F.bunker.moves i j) (w) :
    EPicR.pull t.map ((F.X i).farm.hrz w) = (F.X j).farm.hrz w := by
  obtain ⟨a, rfl⟩ := h
  exact a.pull_hrz _

structure Solid : Prop where
  high : 1 ≤ A.floor
  policy : F.bunker.Policy
  cardinal (M : A.Rig) : (F.dock M).Cardinal
  dock_uniq {i} {M : A.Rig} (d e : M.Dock (F.X i)) : d.transplant = e.transplant
  ok (M : A.Rig) : (F.dock M).transplant.OK
  width (i) {w} (hw : S.ValidWidth w) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ d, (F.X i).farm.hrz w + ε • (F.X i).P.xi -
      (F.X i).farm.cl d ∈ (F.X i).G.positive
  coordinates (i) : (F.X i).Coordinates
  dorsal (i) : (F.X i).Dorsal
  resilient (i) : (F.X i).P.Resilient A.N

namespace Solid

variable {F} (hf : F.Solid)

include hf

lemma square {s} (hs : s ∈ A.bunker.moves M N)
    {i t u} (ht : t ∈ F.bunker.moves (F.port M) i)
    (hu : u ∈ F.bunker.moves (F.port N) i) :
    t.comp (F.dock M).transplant =
      (u.comp (F.dock N).transplant).comp s := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  obtain ⟨c, rfl⟩ := hu
  refine ((F.dock M).transplant_post b).symm.trans ?_
  refine (hf.dock_uniq _ (((F.dock N).post c).pre a)).trans ?_
  refine (((F.dock N).post c).transplant_pre a).trans ?_
  exact congrArg (fun t => t.comp a.transplant) ((F.dock N).transplant_post c)

lemma dock_pull_hrz (M : A.Rig) (w) :
    EPicR.pull (F.dock M).transplant.map (M.farm.hrz w) =
      (F.X (F.port M)).farm.hrz w :=
  (F.dock M).pull_hrz hf.high _

end Solid

end Fort

end Ordnance

/-- High-level existence interface for the two-slot geometry. -/
class FortAPI (S : Shape R) : Prop where
  high : ∃ n : ℕ, ∀ A : Ordnance S, n ≤ A.floor → ∀ f : Fan S,
    ∃ F : A.Fort f, F.Solid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

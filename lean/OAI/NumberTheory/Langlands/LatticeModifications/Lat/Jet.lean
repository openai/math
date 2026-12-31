module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Red
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring

/-! # Jet modules of lattices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {f : R →+* S} {g : S →+* T}

variable (l : ℕ∞) {m : ℕ∞}

/-- The truncated lattice. -/
abbrev Jet (L : Lat p n R) :=
  Change (JetRing.of (p := p) (l := l) (R := R)) L.sub

/-- The projection. -/
abbrev jet (L : Lat p n R) :
    L.sub →ₛₗ[JetRing.of (p := p) (l := l) (R := R)] L.Jet l :=
  toChange _ _

lemma isBC_jet (L : Lat p n R) : IsBC (L.jet l) :=
  isBC_toChange ..

lemma rank_jet (L : Lat p n R) : HasRank (JetRing p l R) (L.Jet l) n :=
  L.rank.baseChange (L.isBC_jet l)

lemma jet_surjective (L : Lat p n R) : Function.Surjective (L.jet l) := by
  intro x
  apply (L.isBC_jet l).inductionOn (motive := fun x ↦ ∃ y, L.jet l y = x) x
  · exact fun y ↦ ⟨y,rfl⟩
  · rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩
    exact ⟨_,map_add _ _ _⟩
  · rintro a _ ⟨y,rfl⟩
    obtain ⟨b,rfl⟩ := JetRing.of_surjective a
    exact ⟨_, map_smulₛₗ _ _ _⟩

variable {l}

def lowerJet (h : l ≤ m) (L : Lat p n R) :
    L.Jet m →ₛₗ[JetRing.lower (p := p) (R := R) h] L.Jet l :=
  Change.map (RingHom.ext fun _ ↦ JetRing.lower_of h _) LinearMap.id

@[simp] lemma lowerJet_jet (h : l ≤ m) (L : Lat p n R) (x : L.sub) :
    L.lowerJet h (L.jet m x) = L.jet l x :=
  Change.map_toChange ..

lemma isBC_lowerJet (h : l ≤ m) (L : Lat p n R) : IsBC (L.lowerJet h) :=
  IsBC.id.change _

def residueJet (h : 0 < l) (L : Lat p n R) :
    L.Jet l →ₛₗ[JetRing.residue (p := p) (R := R) h] L.Red :=
  Change.map (RingHom.ext fun _ ↦ JetRing.residue_of h _) LinearMap.id

@[simp] lemma residueJet_jet (h : 0 < l) (L : Lat p n R) (x : L.sub) :
    L.residueJet h (L.jet l x) = L.red x :=
  Change.map_toChange ..

lemma isBC_residueJet (h : 0 < l) (L : Lat p n R) : IsBC (L.residueJet h) :=
  IsBC.id.change _

variable [ZeroCast S p] [PerfectRing S p] [ZeroCast T p] [PerfectRing T p]
variable {L : Lat p n R} {M : Lat p n S} {N : Lat p n T}

namespace Move

variable (u : Move p n f) (v : Move p n g)

def jetMap (l : ℕ∞) (h : u.act L ≤ M) :
    L.Jet l →ₛₗ[JetRing.map (p := p) (l := l) f] M.Jet l :=
  Change.map (RingHom.ext fun _ ↦ JetRing.map_of ..) (u.restrict h)

@[simp] lemma jetMap_jet (h : u.act L ≤ M) (x : L.sub) :
    u.jetMap l h (L.jet l x) = M.jet l (u.restrict h x) :=
  Change.map_toChange ..

lemma isBC_jetMap (l : ℕ∞) (h : u.act L = M) : IsBC (u.jetMap l h.le) :=
  (u.isBC_restrict h).change _

lemma comp_jetMap (h : u.act L ≤ M) (h' : v.act M ≤ N)
    (h'' : (v.comp u).act L ≤ N) (x : L.Jet l) :
    (v.comp u).jetMap l h'' x = v.jetMap l h' (u.jetMap l h x) := by
  obtain ⟨x,rfl⟩ := L.jet_surjective l x
  rw [jetMap_jet, jetMap_jet, jetMap_jet]; rfl

lemma jetMap_lower (h : u.act L ≤ M) (hl : l ≤ m) (x : L.Jet m) :
    u.jetMap l h (L.lowerJet hl x) = M.lowerJet hl (u.jetMap m h x) := by
  obtain ⟨x,rfl⟩ := L.jet_surjective m x
  simp

lemma jetMap_residue (h : u.act L ≤ M) (hl : 0 < l) (x : L.Jet l) :
    u.redMap h (L.residueJet hl x) = M.residueJet hl (u.jetMap l h x) := by
  obtain ⟨x,rfl⟩ := L.jet_surjective l x
  simp [redMap_red]

end Move

/-- Jet restriction along base change. -/
def jetMap (l : ℕ∞) (f : R →+* S) (h : L.map f = M) :
    L.Jet l →ₛₗ[JetRing.map (p := p) (l := l) f] M.Jet l :=
  (Move.base p n f).jetMap l h.le

lemma isBC_jetMap (l : ℕ∞) (f : R →+* S) (h : L.map f = M) :
    IsBC (jetMap l f h) := (Move.base p n f).isBC_jetMap l h

lemma jetMap_jet (h : L.map f = M) (x : L.sub) (y : M.sub) (e : y.val = mapVec f x.val) :
    jetMap l f h (L.jet l x) = M.jet l y := by
  erw [jetMap, Move.jetMap_jet]
  exact congrArg _ (Subtype.ext e.symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma jetMap_comp (h : L.map f = M) (h' : M.map g = N) (h'' : L.map (g.comp f) = N)
    (x : L.Jet l) :
    jetMap l g h' (jetMap l f h x) = jetMap l (g.comp f) h'' x := by
  obtain ⟨x,rfl⟩ := L.jet_surjective l x
  rw [jetMap, jetMap, Move.jetMap_jet, Move.jetMap_jet]
  symm
  apply jetMap_jet
  funext i
  simp [Ghost.map_comp]

lemma jetMap_id {M : Lat p n S} (x : M.Jet l) :
    jetMap l (RingHom.id S) (map_id M) x = x := by
  obtain ⟨x,rfl⟩ := M.jet_surjective l x
  apply jetMap_jet
  funext i; simp

end OAI.NumberTheory.Langlands.LatticeModifications.Lat

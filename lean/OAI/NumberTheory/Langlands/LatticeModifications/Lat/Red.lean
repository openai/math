module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.LatEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.StepBC

/-! # Reduction of lattices and step quotients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {f : R →+* S} {g : S →+* T}

/-- Reduction modulo p. -/
abbrev Red (L : Lat p n R) :=
  Change (WittVector.constantCoeff : WittVector p R →+* R) L.sub

/-- Reduction map. -/
abbrev red (L : Lat p n R) : L.sub →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] L.Red :=
  toChange _ _

lemma isBC_red (L : Lat p n R) : IsBC L.red := isBC_toChange ..

lemma rank_red (L : Lat p n R) : HasRank R L.Red n :=
  L.rank.baseChange L.isBC_red

/-- Step quotient. -/
abbrev Quot (L M : Lat p n R) :=
  StepQuot (WittVector.constantCoeff : WittVector p R →+* R) L.sub M.sub

/-- Projection to the step quotient. -/
abbrev quot (L M : Lat p n R) : L.sub →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] L.Quot M :=
  stepQuot _ _ _

lemma surjective_red (L : Lat p n R) : Function.Surjective L.red := by
  intro x
  apply L.isBC_red.inductionOn (motive := fun x ↦ ∃ y, L.red y = x) x
  · exact fun y ↦ ⟨y,rfl⟩
  · rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩
    exact ⟨_, map_add _ _ _⟩
  · rintro s _ ⟨y,rfl⟩
    exact ⟨_, (L.red.map_smulₛₗ (WittVector.teichmuller p s) y).trans (by simp)⟩

lemma surjective_quot (L M : Lat p n R) : Function.Surjective (L.quot M) :=
  (Submodule.mkQ_surjective _).comp L.surjective_red

namespace Move

variable [ZeroCast S p] [PerfectRing S p]
variable {L M : Lat p n R} {L' M' : Lat p n S}
variable (u : Move p n f)

/-- Map on reductions. -/
def redMap (h : u.act L ≤ L') : L.Red →ₛₗ[f] L'.Red :=
  Change.map rfl (u.restrict h)

lemma redMap_red (h : u.act L ≤ L') (x : L.sub) :
    u.redMap h (L.red x) = L'.red (u.restrict h x) :=
  Change.map_toChange ..

lemma isBC_redMap (h : u.act L = L') : IsBC (u.redMap h.le) :=
  (u.isBC_restrict h).change _

/-- Map on quotients. -/
def quotMap (hl : u.act L ≤ L') (hm : u.act M ≤ M') :
    L.Quot M →ₛₗ[f] L'.Quot M' :=
  stepQuotMap (f := u.linear) rfl (u.act_le.mp hl) (u.act_le.mp hm)

lemma quotMap_quot (hl : u.act L ≤ L') (hm : u.act M ≤ M') (x : L.sub) :
    u.quotMap hl hm (L.quot M x) = L'.quot M' (u.restrict hl x) :=
  stepQuotMap_apply ..

lemma isBC_quotMap (h : M ≤ L) (hl : u.act L = L') (hm : u.act M = M') :
    IsBC (u.quotMap hl.le hm.le) := by
  subst L' M'
  exact isBC_stepQuotMap _ _ _ h (u.isBC_restrict rfl) rfl

lemma down {r} (h : Down r L M) : Down r (u.act L) (u.act M) :=
  h.baseChange (τ := f) (f := u.linear) rfl (map_natCast _ _) _ (u.isBC_restrict rfl)

lemma point_down {r} (h : Down r L M) (h' : Down r L' M')
    (hl : u.act L = L') (hm : u.act M = M') :
    h'.point = h.point.map (u.isBC_redMap hl) := by
  subst L' M'
  exact h.point_baseChange (τ := f) (f := u.linear) rfl (map_natCast _ _) _ (u.isBC_restrict rfl)

variable [ZeroCast T p] [PerfectRing T p] (v : Move p n g)
variable {L'' M'' : Lat p n T}

lemma comp_redMap (h : u.act L ≤ L') (h' : v.act L' ≤ L'')
    (h'' : (v.comp u).act L ≤ L'') (x) :
    (v.comp u).redMap h'' x = v.redMap h' (u.redMap h x) := by
  obtain ⟨x,rfl⟩ := L.surjective_red x
  rw [redMap_red, redMap_red, redMap_red]; rfl

lemma comp_quotMap (hl : u.act L ≤ L') (hm : u.act M ≤ M')
    (hl' : v.act L' ≤ L'') (hm' : v.act M' ≤ M'')
    (hl'' : (v.comp u).act L ≤ L'') (hm'' : (v.comp u).act M ≤ M'') (x) :
    (v.comp u).quotMap hl'' hm'' x = v.quotMap hl' hm' (u.quotMap hl hm x) := by
  obtain ⟨x,rfl⟩ := L.surjective_quot M x
  rw [quotMap_quot, quotMap_quot, quotMap_quot]; rfl

end Move
end OAI.NumberTheory.Langlands.LatticeModifications.Lat

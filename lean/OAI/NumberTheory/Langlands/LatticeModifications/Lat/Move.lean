module

public import OAI.NumberTheory.Langlands.IsBC.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Scale

/-! # Moving lattices with simultaneous base change and transport -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {f : R →+* S} {g : S →+* T}

variable (p n) in
/-- A move over `f` is a semilinear change of basis of the ambient product module. -/
@[ext] structure Move (f : R →+* S) where
  vec : Vec p n R →ₛₗ[Ghost.map (p := p) f] Vec p n S
  isBC : IsBC vec

namespace Move
variable (u : Move p n f) (v : Move p n g)

/-- Underlying Witt-semilinear map. -/
def linear : Vec p n R →ₛₗ[WittVector.map (p := p) f] Vec p n S where
  toFun := u.vec
  map_add' := map_add u.vec
  map_smul' r x := by
    rw [← algebraMap_smul (Ghost p R), u.vec.map_smulₛₗ,
      Ghost.map_witt, algebraMap_smul]

@[simp] lemma linear_apply (x : Vec p n R) : u.linear x = u.vec x := rfl

variable (p n) in
/-- Coordinate-preserving move. -/
def base (f : R →+* S) : Move p n f :=
  ⟨_, isBC_latEntry ..⟩

@[simp] lemma base_vec (f : R →+* S) (x : Vec p n R) :
    (base p n f).vec x = mapVec f x := rfl

/-- Adjust by an automorphism at the target. -/
def adjust (e : Aut p n S) : Move p n f :=
  ⟨_, (IsBC.equiv e).comp u.isBC⟩

@[simp] lemma adjust_vec (e : Aut p n S) (x : Vec p n R) :
    (u.adjust e).vec x = e (u.vec x) := rfl

/-- An automorphism as a move. -/
def ofAut (e : Aut p n R) : Move p n (RingHom.id R) :=
  (base p n _).adjust e

@[simp] lemma ofAut_vec (e : Aut p n R) (x : Vec p n R) :
    (ofAut e).vec x = e x := by
  rw [ofAut, adjust_vec, base_vec]
  congr 1
  ext : 1
  simp

/-- The adjustment after base change. -/
def aut : Aut p n S :=
  (base p n f).isBC.compare u.isBC

lemma aut_base (x : Vec p n R) : u.aut (mapVec f x) = u.vec x :=
  (base p n f).isBC.compare_apply u.isBC x

lemma base_adjust_aut : (base p n f).adjust u.aut = u :=
  Move.ext (LinearMap.ext u.aut_base)

local instance : RingHomCompTriple (Ghost.map (p := p) f) (Ghost.map g)
    (Ghost.map (g.comp f)) := ⟨(Ghost.map_comp g f).symm⟩

/-- Composition. -/
def comp (v : Move p n g) (u : Move p n f) : Move p n (g.comp f) :=
  ⟨_, v.isBC.comp u.isBC⟩

@[simp] lemma comp_vec (x : Vec p n R) : (v.comp u).vec x = v.vec (u.vec x) := rfl

lemma vec_scale (i : ℤ) (x : Vec p n R) :
    u.vec (scale i x) = scale i (u.vec x) := by
  rw [scale_apply, scale_apply, u.vec.map_smulₛₗ, map_power]

section
local instance : RingHomCompTriple (WittVector.map (p := p) f)
    (algebraMap _ (Ghost p S)) ((algebraMap _ _).comp (WittVector.map f)) := ⟨rfl⟩

lemma inc_span (L : Lat p n R) :
    IsBC ((inc _).comp (spanMapRestrict u.linear L.sub)) := by
  have : RingHomCompTriple (algebraMap (WittVector p R) (Ghost p R)) (Ghost.map f)
      ((algebraMap _ _).comp (WittVector.map (p := p) f)) :=
    ⟨RingHom.ext fun _ ↦ Ghost.map_witt _ _⟩
  exact u.isBC.comp L.isBC

variable [ZeroCast S p] [PerfectRing S p]

/-- Action on lattices. -/
def act (L : Lat p n R) : Lat p n S :=
  ofSpan _ L.rank (spanMapRestrict u.linear L.sub)
    (u.inc_span L) spanMap_spanMapRestrict

lemma isBC_span (L : Lat p n R) :
    IsBC (spanMapRestrict u.linear L.sub) :=
  isBC_ofSpan L.rank _ (u.inc_span L) spanMap_spanMapRestrict

end

variable [ZeroCast S p] [PerfectRing S p]

lemma act_sub (L : Lat p n R) : (u.act L).sub = spanMap u.linear L.sub := rfl

lemma act_le {L : Lat p n R} {M : Lat p n S} :
    u.act L ≤ M ↔ ∀ x ∈ L.sub, u.vec x ∈ M.sub := by
  change spanMap _ _ ≤ _ ↔ _
  rw [spanMap_le]
  rfl

lemma mem_act {L : Lat p n R} {x : Vec p n R} (hx : x ∈ L.sub) : u.vec x ∈ (u.act L).sub :=
  u.act_le.mp le_rfl x hx

lemma act_mono : Monotone u.act :=
  fun _ _ h ↦ spanMap_mono (f := u.linear) h

/-- Restriction to a pair of lattices. -/
def restrict {L : Lat p n R} {M : Lat p n S} (h : u.act L ≤ M) :
    L.sub →ₛₗ[WittVector.map (p := p) f] M.sub :=
  u.linear.restrict (u.act_le.mp h)

variable {L : Lat p n R} {M : Lat p n S}

@[simp] lemma restrict_val (h : u.act L ≤ M) (x : L.sub) :
    (u.restrict h x).val = u.vec x.val := rfl

lemma isBC_restrict (h : u.act L = M) : IsBC (u.restrict h.le) := by
  subst M
  exact u.isBC_span L

lemma act_eq (l : L.sub →ₛₗ[WittVector.map (p := p) f] M.sub)
    (bc : IsBC l) (comm : ∀ x : L.sub, (l x).val = u.vec x.val) :
    u.act L = M := by
  apply le_antisymm
  · exact u.act_le.mpr fun x hx ↦ (comm ⟨x,hx⟩) ▸ (l ⟨x,hx⟩).property
  · intro x hx
    apply bc.inductionOn (motive := fun x ↦ x.val ∈ (u.act L).sub) ⟨x, hx⟩
    · intro x
      rw [comm]
      exact u.mem_act x.property
    · exact fun _ _ => add_mem
    · exact fun s _ => Submodule.smul_mem _ s

@[simp] lemma base_act (f : R →+* S) (L : Lat p n R) :
    (base p n f).act L = L.map f := rfl

@[simp] lemma adjust_act (e : Aut p n S) (L : Lat p n R) :
    (u.adjust e).act L = transport e (u.act L) :=
  (u.adjust e).act_eq _ ((IsBC.equiv (transportEquiv e _)).comp
    (u.isBC_restrict rfl)) (fun _ ↦ rfl)

lemma act_aut (L : Lat p n R) : u.act L = transport u.aut (L.map f) :=
  (congrArg (fun u ↦ u.act L) u.base_adjust_aut.symm).trans (adjust_act ..)

@[simp] lemma ofAut_act (e : Aut p n S) (M : Lat p n S) :
    (ofAut e).act M = transport e M := by simp [ofAut]

@[simp] lemma act_shrink [ZeroCast R p] [PerfectRing R p] (i : ℤ) (L : Lat p n R) :
    u.act (shrinkBy i L) = shrinkBy i (u.act L) := by simp [act_aut]

lemma shrinkHom [ZeroCast R p] [PerfectRing R p] : ShrinkHom u.act :=
  ⟨u.act_mono, u.act_shrink⟩

@[simp] lemma comp_act [ZeroCast T p] [PerfectRing T p] (L : Lat p n R) :
    (v.comp u).act L = v.act (u.act L) := by
  have : RingHomCompTriple (WittVector.map (p := p) f) (WittVector.map g)
      (WittVector.map (g.comp f)) := ⟨rfl⟩
  exact (v.comp u).act_eq _ ((v.isBC_restrict rfl).comp (u.isBC_restrict rfl)) (fun _ ↦ rfl)

omit [ZeroCast S p] [PerfectRing S p] in
lemma ext_lattice {u u' : Move p n f} (L : Lat p n R)
    (h : ∀ x ∈ L.sub, u.vec x = u'.vec x) : u = u' :=
  Move.ext (L.isBC.ext (fun x ↦ h _ x.property))

variable (L M) (l : L.sub →ₛₗ[WittVector.map (p := p) f] M.sub) (bc : IsBC l)

/-- Extend a BC map of underlying modules. -/
def extend (bc : IsBC l) : Move p n f where
  vec := L.isBC.liftSquare (Ghost.map f) l (inc M.sub)
    (RingHom.ext fun _ ↦ Ghost.map_witt _ _)
  isBC := L.isBC.square bc M.isBC
    (RingHom.ext fun _ ↦ Ghost.map_witt _ _) (fun _ ↦ L.isBC.liftSquare_apply ..)

omit [ZeroCast S p] [PerfectRing S p] in
lemma extend_vec (x : L.sub) :
    (extend L M l bc).vec x.val = (l x).val :=
  L.isBC.liftSquare_apply _ l _ (RingHom.ext fun _ ↦ Ghost.map_witt _ _) x

lemma extend_act : (extend L M l bc).act L = M :=
  act_eq _ l bc (fun x ↦ (extend_vec L M l bc x).symm)

end Move
end OAI.NumberTheory.Langlands.LatticeModifications.Lat

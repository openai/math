module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil

/-!
# Certification of a projective pencil

Input definitions. An atlas is licensed by an edict together with (origin,
direction) fees and disjoint regions. The construction theorem will show that
this suffices for a pencil in the tester. There is also a freshness criterion
on individual directions to have atlases for all interior stencils.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I σ D ι : Type} {M : Machine I} {d : σ → ℕ}

/-- Atlas footprint. -/
def Atlas.whole [Finite σ] (A : Atlas M d) (i : I) : Tokens :=
  letI := Fintype.ofFinite σ
  A.origin.use i ∪ Finset.univ.biUnion (fun a => (A.axis a).whole i)

/-- Revision on a smaller set of roles and smaller storage region
(for use in tensoring testers). -/
@[instance_reducible]
def Edict.cut (e : Edict M D ι) (a : Roles I) (r : Region M) : Edict M D ι :=
  { e with roles := a, region := r }

/-- Two cuts occupy disjoint roles and regions inside the main ones. -/
def Edict.Fork (e : Edict M D ι) (a : Roles I) (r : Region M) (b : Roles I) (s : Region M) : Prop :=
  ∀ᶠ i in e.st.U.f, a i ⊆ e.roles i ∧ b i ⊆ e.roles i ∧ Disjoint (a i) (b i) ∧
    r i ≤ e.region i ∧ s i ≤ e.region i ∧ Disjoint (r i) (s i)

variable [AddCommGroup D]

/-- Fee of an atlas sheet. -/
def Atlas.tag [Finite σ] (o : Entry I D) (θ : σ → ℚ →+ Entry I D)
    (x : σ → ℚ) : Entry I D :=
  letI := Fintype.ofFinite σ
  o + ∑ a, θ a (x a)

/-- Sheets of the atlas. -/
@[instance_reducible]
def Atlas.sheet [Finite σ] (A : Atlas M d) (o : Entry I D)
    (θ : σ → ℚ →+ Entry I D) (x : σ → ℚ) : Sheet M.N D :=
  ⟨A.box x, Atlas.tag o θ x⟩

/-- Stencil corresponding to the fees. -/
def Edict.stencil (e : Edict M D ι) (o : Entry I D)
    (θ : σ → ℚ →+ Entry I D) : Lab.Stencil σ ι :=
  ⟨e.head.lab o, fun a => e.head.lab (θ a 1)⟩

/-- Fee lines suitable for gridding. The approach condition in both directions
means widths are actually on target eventually. -/
def Edict.GridFee (e : Edict M D ι) (θ : ℚ →+ Entry I D) : Prop :=
  ∀ t, Approaches e.st.U e.st.F (θ t).year (θ t).width

/-- An atlas licensed for construction of a pencil. Each axis must have
the claimed fee and be itself licensed. -/
structure Atlas.Licit (A : Atlas M d) (e : Edict M D ι) (o : Entry I D)
    (θ : σ → ℚ →+ Entry I D) (r : σ → Region M) : Prop where
  origin : Parcel M e.st e.roles ⟨A.origin, o⟩
  rank : rank M e.st.U A.origin = 1
  fee (a) : e.GridFee (θ a)
  axis (a) : (A.axis a).Licit e.loom (θ a) (r a)
  fresh (a) : ∀ᶠ i in e.st.U.f, Disjoint (A.origin.use i) ((A.axis a).whole i)
  disj : Pairwise fun a b =>
    ∀ᶠ i in e.st.U.f, Disjoint ((A.axis a).whole i) ((A.axis b).whole i)
  regions : Pairwise fun a b => ∀ᶠ i in e.st.U.f, Disjoint (r a i) (r b i)

/-- Supply criterion: any one interior direction can be gridded,
in any subbank and avoiding any previously budgeted tokens. -/
def Edict.GridRenew (e : Edict M D ι) (d : ℕ) : Prop :=
  ∀ z : ι → ℚ, e.head.cone.Pos (Lab.qr z) →
  ∀ r : Region M, (∀ᶠ i in e.st.U.f, r i ≤ e.region i ∧ (M.bench i).S.Bank (r i)) →
  ∀ W : I → Tokens, Usage e.st.U e.st.K e.st.F e.roles W →
    ∃ (n : ℕ) (θ : ℚ →+ Entry I D) (g : Grid M n),
      n ≤ d ∧ e.head.lab (θ 1) = z ∧ e.GridFee θ ∧ g.Licit e.loom θ r ∧
      ∀ᶠ i in e.st.U.f, Disjoint (W i) (g.whole i)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

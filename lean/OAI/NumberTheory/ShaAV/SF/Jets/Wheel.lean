module

public import OAI.NumberTheory.ShaAV.SF.Arch.Frame
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaAV.SF.Jets.Transmit
public import OAI.NumberTheory.ShaFiniteness.Jets.Wheel

/- Modified from ShaFiniteness.Jets.Wheel; see also credits in ShaFiniteness. -/

/-!
## The forward operator

We multiply the (twisted) transfers in a fixed order, then include
the inverse of the branch permutation on the right.

This file records the construction and basic triangularity and unit
properties. The proof of the specification breaks up into two parts:
global and local. The global part establishes
the comparisons for *arbitrary* fixed paths beginning at given sites.
The local part uses these for paths suitably chosen at the place in
question to conclude the full `SpecsV`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC NSA Pas Jets Filter

variable {u : ParamV} {M : Type}

section
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
  (S : SwitchV A M)

def SwitchV.gatesV (l : LayoutV u M) (i : u.Index) :=
  Jets.gatesV A l (u.lvl_dvd i) (S.β i)

end

namespace Jets

namespace Raw.Factory
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    (F : Factory A)

abbrev Path (i : u.Index) := (F.table i).Path
abbrev Paths := ∀ i, F.Path i

def quiet : F.Paths := fun i => (F.table i).still

def tor (i : u.Index) (t : u.Γ) := (F.table i).tor t

lemma site_t (i t) : (F.table i).Site (F.tor i t) := (F.table i).site_tor t

lemma site_z (S : SwitchV A M) (i σ) : (F.table i).Site (S.z i σ) :=
  (F.table i).site_z S i rfl σ

end Raw.Factory

def wheelV (u : ParamV) : List u.Index :=
  none :: ((List.finRange u.cap).map some)

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

section
variable (i : u.Index) (P : D.arena.Zone) (a : F.Path i)

def bend : D.script.R := Op.inflate (W.station i) (twistV u _ _ (S.gatesV l i))

def raw : D.script.R := Op.inflate (W.both i)
  (Op.ofMatrix ★[j := u.j D.n s i,k := u.k D.n s]((F.table i).forward P a j k))

def term : D.script.R :=
  Ring.inverse (W.bend l S i) * W.raw F i P a * W.bend l S i

end

def ride (σ : D.script.Br) (P : u.Index → D.arena.Zone) (a : F.Paths) :
    D.script.R :=
  ((wheelV u).map (fun i => W.term F l S i (P i) (a i))).prod *
    Op.gate ((permV D l σ)⁻¹)

def hub : D.script.Bop :=
  fun σ => W.ride F l S σ (fun i => S.z i σ) F.quiet

end WorkshopV

variable {D : ActDataV u} {s : ℝ} {W : WorkshopV D s} {F : Raw.Factory D.arena}

lemma TriV.mul {X Y} (hx : TriV W X) (hy : TriV W Y) : TriV W (X * Y) := by
  intro x y g h
  obtain ⟨_,_,_,h₁,h₂⟩ := via h
  exact (hx _ _ _ h₁).trans (hy _ _ _ h₂)

lemma TriV.gate (g : Gate) : TriV W (Op.gate g) := by
  intro x y a h
  rw [Op.coeff_gate] at h
  split at h
  next he => rw [he.1]
  exact (h rfl).elim

namespace WorkshopV

variable (W F) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index) {P : D.arena.Zone}
  (a : F.Path i)

lemma both_apply (x : D.S) : W.both i x = ipair (W.station i x) (W.probe x) :=
  hpPair_apply ..

include W in
lemma late {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) : ★[j := u.j D.n s i](p j) := by
  have h' := (u.j_sized D.large W.pos i).dyadic_atTop (h.mono (fun _ hj _ => hj))
  standardize with h'
  exact h'

lemma raw_unit (hp : (F.table i).Site P) : IsUnit (W.raw F i P a) := by
  apply Op.inflate_isUnit
  rw [Op.isUnit_ofMatrix,isUnit_iff_exists]
  have hj := W.late i (F.table i).runs
  standardize with hj
  rw [← isUnit_iff_exists]
  exact hj.forward_unit hp a _

lemma raw_tri (hp : (F.table i).Site P) : TriV W (W.raw F i P a) := by
  intro x y g h
  unfold raw at h
  have he := plug_ne h
  rw [both_apply,both_apply] at he
  have hj := W.late i (F.table i).runs
  standardize with hj he
  exact hj.forward_tri hp a _ _ _ he

def hubFrame (W : WorkshopV D s) (i : u.Index) : Arch.FrameV D (u.lvl i) where
  point := Arch.FrameV.readPoint (W.station i)
  raw := 1

lemma bend_eq : W.bend l S i = (W.hubFrame i).bend (S.gatesV l i) :=
  (W.hubFrame i).inflate_twist _ _ rfl

lemma bend_unit : IsUnit (W.bend l S i) := by
  rw [bend_eq]
  exact Arch.FrameV.bend_unit ..

lemma bend_good : (W.bend l S i).Good D.n := by
  rw [bend_eq]
  exact Arch.FrameV.bend_good ..

lemma bend_inv_good : (Ring.inverse (W.bend l S i)).Good D.n := by
  rw [bend_eq,Arch.FrameV.bend_inverse]
  exact Arch.FrameV.bend_good ..

lemma bend_inv : Ring.inverse (W.bend l S i) =
    Op.inflate (W.station i) (twistV u _ _ (S.gatesV l i)⁻¹) := by
  rw [bend_eq,Arch.FrameV.bend_inverse,(W.hubFrame i).inflate_twist _ _ rfl]

lemma station_tri (X : Op _ D.K Gate) : TriV W (Op.inflate (W.station i) X) :=
  fun _ _ _ h => by rw [Op.diag_inflate (W.orth_probe i).symm h]

lemma bend_tri : TriV W (W.bend l S i) :=
  W.station_tri _ _

lemma bend_inv_tri : TriV W (Ring.inverse (W.bend l S i)) := by
  rw [bend_inv]
  exact W.station_tri _ _

lemma term_tri (hp : (F.table i).Site P) : TriV W (W.term F l S i P a) :=
  ((W.bend_inv_tri l S i).mul (W.raw_tri _ _ _ hp)).mul (W.bend_tri l S i)

end WorkshopV
end Jets
end OAI.NumberTheory.ShaFiniteness

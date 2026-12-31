module

public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Splitting subobjects in a rack

We use `Rack` (alias `BiproData.On`) for a finite biproduct presentation
of a fixed object. Work directly with projections and inclusions (e.g.
`Fans` says these arrows preserve the cuts in question). In particular
one need not transport across a chosen isomorphism every time a new
way of splitting the same wires is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open scoped Ac

variable {C : Ac} {I J : Type*}

abbrev Rack (A : C) (X : I → C) := BiproData.On X A

variable {A B : C} {X : I → C}

def entry {Y : J → C} (r : Rack A X) (s : Rack B Y)
    (f : Mor A B) (j : J) (i : I) : Mor (X i) (Y j) :=
  r.incl i ≫ₐ f ≫ₐ s.proj j

/-- Alignment of an arrow with component arrows. -/
structure Lines {Y : I → C} (r : Rack A X) (s : Rack B Y)
    (f : Mor A B) (g : ∀ i, Mor (X i) (Y i)) : Prop where
  proj (i) : f ≫ₐ s.proj i = r.proj i ≫ₐ g i
  incl (i) : r.incl i ≫ₐ f = g i ≫ₐ s.incl i

/-- Alignment of a subobject with component subobjects. -/
structure Fans [Abel C] (r : Rack A X) (U : Sb A) (V : ∀ i, Sb (X i)) : Prop where
  proj (i) : (r.proj i).Sends U (V i)
  incl (i) : (r.incl i).Sends (V i) U

namespace Rack
variable [Finite I]

def std (X : I → C) : Rack (bipro X) X where
  incl := bipro.incl _
  proj := bipro.proj _
  diag := bipro.incl_proj _
  off := bipro.incl_proj_ne _
  ext_out := bipro.ext_out

theorem fans_std [Abel C] (V : ∀ i, Sb (X i)) :
    Fans (std X) (Sb.prodPi V) V :=
  ⟨fun i _ hx => hx i, fun _ _ hx => Sb.incl_mem_prodPi.mpr hx⟩

theorem lines_std {Y : I → C} (g : ∀ i, Mor (X i) (Y i)) :
    Lines (std X) (std Y) (bipro.map g) g :=
  ⟨bipro.map_proj _,bipro.incl_map _⟩

variable (r : Rack A X)

abbrev iso : IsoA A (bipro X) := r.data.iso

theorem proj_iso i : r.iso.hom ≫ₐ bipro.proj X i = r.proj i :=
  r.data.iso_hom_proj _

theorem incl_iso i : bipro.incl X i ≫ₐ r.iso.inv = r.incl i :=
  r.data.incl_iso_inv _

def map {D : Ac} (F : AF C D) : Rack (F A) (fun i => F (X i)) :=
  (F.mapBipro r.data).toOn

end Rack

namespace Fans

variable [Abel C] {r : Rack A X} {U : Sb A} {V : ∀ i, Sb (X i)}

theorem iso [Finite I] (h : Fans r U V) :
    r.iso.hom.push U = Sb.prodPi V := by
  apply le_antisymm
  · apply Sb.le_prodPi_iff.mpr
    intro i
    rw [← Mor.seq_push, r.proj_iso]
    exact Mor.sends_iff_push.mp (h.proj i)
  · change _ ≤ r.iso.symm.inv.push _
    rw [← r.iso.symm.pull_eq_push]
    refine Sb.prodPi_le_iff.mpr (fun i => ?_)
    rw [← Mor.seq_pull, IsoA.symm_hom, r.incl_iso]
    exact h.incl i

theorem le [Finite I] {T : Sb A} {W : ∀ i, Sb (X i)}
    (h : Fans r U V) (k : Fans r T W) (l : ∀ i, V i ≤ W i) : U ≤ T := by
  rw [← r.iso.hom_monic.pull_push U, ← r.iso.hom_monic.pull_push T, h.iso, k.iso]
  exact Mor.pull_mono _ (Sb.prodPi_le_prodPi.mpr l)

theorem unique [Finite I] {T : Sb A} (h : Fans r U V) (k : Fans r T V) : U = T :=
  le_antisymm (h.le k fun _ => le_rfl) (k.le h fun _ => le_rfl)

theorem rank [Finite I] [Measured C] (h : Fans r U V) :
    rk U = ∑ᶠ i, rk (V i) := by
  let := Fintype.ofFinite I
  have a : rk (r.iso.hom.push U) = rk U := (len _).sb_push_monic r.iso.hom_monic _
  rw [← a, h.iso, finsum_eq_sum_of_fintype]
  exact (len _).sb_prodPi V

theorem top (r : Rack A X) : Fans r ⊤ (fun _ => ⊤) :=
  ⟨fun _ => fun _ _ => trivial, fun _ => fun _ _ => trivial⟩

theorem inf {T : Sb A} {W : ∀ i, Sb (X i)}
    (h : Fans r U V) (k : Fans r T W) :
    Fans r (U ⊓ T) (fun i => V i ⊓ W i) where
  proj i _ hx := ⟨h.proj i hx.1, k.proj i hx.2⟩
  incl i _ hx := ⟨h.incl i hx.1, k.incl i hx.2⟩

theorem gap_sum [Finite I] [Measured C] {T : Sb A} {W : ∀ i, Sb (X i)}
    (h : Fans r U V) (k : Fans r T W) :
    gap U T = ∑ᶠ i, gap (V i) (W i) := by
  let := Fintype.ofFinite I
  simp only [gap, h.rank, (h.inf k).rank, finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib]

theorem sup {T : Sb A} {W : ∀ i, Sb (X i)}
    (h : Fans r U V) (k : Fans r T W) :
    Fans r (U ⊔ T) (fun i => V i ⊔ W i) where
  proj i := by
    rw [Mor.sends_iff_push, Mor.push_sup]
    exact sup_le_sup (Mor.sends_iff_push.mp (h.proj i)) (Mor.sends_iff_push.mp (k.proj i))
  incl i := by
    rw [Mor.sends_iff_push, Mor.push_sup]
    exact sup_le_sup (Mor.sends_iff_push.mp (h.incl i)) (Mor.sends_iff_push.mp (k.incl i))

theorem map [Finite I] {D : Ac} [Abel D] (F : AF C D) (h : Fans r U V) :
    Fans (r.map F) (F.sub U) (fun i => F.sub (V i)) :=
  ⟨fun i => F.map_sends (h.proj i), fun i => F.map_sends (h.incl i)⟩

/-- Recover one component by pullback along inclusion. -/
theorem pull_incl (h : Fans r U V) (i) :
    (r.incl i).pull U = V i := by
  refine le_antisymm ?_ (h.incl i)
  have a := Mor.pull_mono (r.incl i) (Mor.sends_iff_pull.mp (h.proj i))
  rwa [← Mor.seq_pull, r.diag, Mor.aid_pull] at a

end Fans

namespace Lines
variable {Y : I → C} {r : Rack A X} {s : Rack B Y}
  {f : Mor A B} {g : ∀ i, Mor (X i) (Y i)}

theorem map [Finite I] {D : Ac} (F : AF C D) (h : Lines r s f g) :
    Lines (r.map F) (s.map F) (F.map f) (fun i => F.map (g i)) := by
  exact ⟨fun i => (F.map_seq ..).symm.trans
    ((congrArg F.map (h.proj i)).trans (F.map_seq ..)),
    fun i => (F.map_seq ..).symm.trans
    ((congrArg F.map (h.incl i)).trans (F.map_seq ..))⟩

variable [Abel C]

theorem pull {T : Sb B} {W : ∀ i, Sb (Y i)}
    (h : Lines r s f g) (k : Fans s T W) :
    Fans r (f.pull T) (fun i => (g i).pull (W i)) where
  proj i := by
    rw [Mor.sends_iff_pull, ← Mor.seq_pull, ← h.proj, Mor.seq_pull]
    exact Mor.pull_mono _ (k.proj i)
  incl i := by
    rw [Mor.sends_iff_pull, ← Mor.seq_pull, h.incl, Mor.seq_pull]
    exact Mor.pull_mono _ (k.incl i)

theorem push {U : Sb A} {V : ∀ i, Sb (X i)}
    (h : Lines r s f g) (k : Fans r U V) :
    Fans s (f.push U) (fun i => (g i).push (V i)) where
  proj i := by
    rw [Mor.sends_iff_push, ← Mor.seq_push, h.proj, Mor.seq_push]
    exact Mor.push_mono _ (Mor.sends_iff_push.mp (k.proj i))
  incl i := by
    rw [Mor.sends_iff_push, ← Mor.seq_push, ← h.incl, Mor.seq_push]
    exact Mor.push_mono _ (Mor.sends_iff_push.mp (k.incl i))

theorem range (h : Lines r s f g) :
    Fans s f.range (fun i => (g i).range) := by
  simpa only [Mor.push_top] using h.push (Fans.top r)

theorem sends [Finite I] {U : Sb A} {V : ∀ i, Sb (X i)}
    {T : Sb B} {W : ∀ i, Sb (Y i)}
    (h : Lines r s f g) (a : Fans r U V) (b : Fans s T W)
    (l : ∀ i, (g i).Sends (V i) (W i)) : f.Sends U T :=
  a.le (h.pull b) l

end Lines

variable [Finite I] [Finite J] {Y : J → C}
  (r : Rack A X) (s : Rack B Y) (f : Mor A B)

theorem map_entry {D : Ac} (F : AF C D) (j : J) (i : I) :
    entry (r.map F) (s.map F) (F.map f) j i = F.map (entry r s f j i) := by
  simp only [entry, AF.map_seq]
  rfl

theorem turn :
    f ≫ₐ s.iso.hom = r.iso.hom ≫ₐ bipro.matrix (entry r s f) := by
  have e : bipro.entry (r.iso.inv ≫ₐ f ≫ₐ s.iso.hom) = entry r s f := by
    funext j i
    simp only [bipro.entry, entry, Mor.seq_assoc, s.proj_iso]
    rw [← Mor.seq_assoc, r.incl_iso]
  rw [← e,bipro.matrix_entry]
  simp

theorem Fans.entry_sends [Abel C] {U : Sb A} {V : ∀ i, Sb (X i)}
    {T : Sb B} {W : ∀ i, Sb (Y i)}
    (a : Fans r U V) (b : Fans s T W)
    (h : ∀ j i, (entry r s f j i).Sends (V i) (W j)) : f.Sends U T := by
  rw [Mor.sends_iff_push, ← s.iso.hom_monic.pull_push T, ← Mor.sends_iff_pull,
    Mor.sends_iff_push, ← Mor.seq_push, turn r s, Mor.seq_push, b.iso,a.iso,
    ← Mor.sends_iff_push, bipro.sends_iff_entry]
  simpa only [bipro.entry_matrix] using h

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

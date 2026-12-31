module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.PiQuo
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! Air: knitting in fogged worlds, exact and with the expected cost. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Filter
open scoped Topology ENNReal
namespace Knit

variable [Serre.Available.{0}] {I K : Type} {J : I → Type}
    {U : UFrame I} {g : ∀ i, Fog (J i)} {V : UFrame K} (w : Knit U g V)

def raw : AF (Ac.pi fun i => (g i).sky) w.flat.world :=
  w.gather.seq w.flat.F

lemma raw_exact : w.raw.Exact := by
  intro _ _ _ _ _ h
  exact w.flat.exact (w.gather_exact h)

lemma kills (X) (h : (PiQuo.kernel fun i => (g i).thin).null X) :
    IsZeroA (w.raw X) := by
  apply (w.flat.ν_eq_zero _).mp
  refine tendsto_nhds_unique (w.tendsto_raw X) (tendsto_const_nhds.congr fun i => ?_)
  have e := ((g i).ν_eq_zero ((g i).F (X i))).mpr (((g i).quo.null_iff (X i)).mp (h i))
  rw [e, ENNReal.zero_div]

/-- Knitting on worlds. -/
def air : Fuse (fun i => (g i).world) w.flat.world where
  af := PiQuo.desc (fun i => (g i).quo) w.raw w.raw_exact w.kills
  exact := PiQuo.desc_exact (fun i => (g i).quo) w.raw w.raw_exact w.kills

variable (X Y : ∀ i j, (g i).C j)

lemma obj :
    w.air.obj (fun i => (g i).fuse.obj (X i)) =
      w.flat.fuse.obj (fun k => X (w.row k) (w.col k)) := rfl

lemma map (f : ∀ i j, Mor (X i j) (Y i j)) :
    w.air.map (fun i => (g i).fuse.map (f i)) =
      w.flat.fuse.map (fun k => f (w.row k) (w.col k)) :=
  PiQuo.desc_map (fun i => (g i).quo) w.raw w.raw_exact w.kills
    (Ac.piMor (C := fun i => (g i).sky) (X := X) (Y := Y) (fun i => Ac.piMor (f i)))

lemma cut (s : ∀ i j, Sb (X i j)) :
    w.air.cut (fun i => (g i).fuse.cut (s i)) =
      w.flat.fuse.cut (fun k => s (w.row k) (w.col k)) := by
  let z i j := (s i j).obj
  let f : ∀ i j, Mor (z i j) (X i j) := fun i j => (s i j).incl
  have lhs := w.air.cut_range (fun i => (g i).fuse.map (f i))
  have rhs := w.flat.fuse.cut_range (fun k => f (w.row k) (w.col k))
  have h : ∀ i j, (f i j).range = s i j := fun i j => Sb.range_incl _
  -- LHS
  have l : w.air.cut (fun i => (g i).fuse.cut (s i)) =
      (w.air.map (fun i => (g i).fuse.map (f i))).range := by
    refine Eq.trans ?_ lhs
    simp_rw [← Fuse.cut_range, h]
  simp_rw [h] at rhs
  exact l.trans ((congrArg Mor.range (w.map z X f)).trans rhs.symm)

lemma depth (x : ∀ i, (g i).world) :
    w.flat.depth (w.air.obj x) = w.air.map (fun i => (g i).depth (x i)) :=
  (w.map (fun i => (g i).repr (x i)) (fun i => (g i).repr (x i))
    (fun i j => ((g i).p j).depth _)).symm

/-- Normalized cost. -/
def price (i : I) (x : (g i).world) := (g i).ν x / ENNReal.ofReal (w.a i)

lemma price_zero {i} {x} (h : IsZeroA x) : w.price i x = 0 := by
  rw [price, ((g i).ν_eq_zero _).mpr h, ENNReal.zero_div]

variable (x : ∀ i, (g i).world)

lemma tendsto :
    Tendsto (fun i => w.price i (x i)) U.f (𝓝 (w.flat.ν (w.air.obj x))) :=
  w.tendsto_raw (fun i => (g i).repr (x i))

lemma isZero :
    IsZeroA (w.air.obj x) ↔ Tendsto (fun i => w.price i (x i)) U.f (𝓝 0) := by
  rw [← Fog.ν_eq_zero]
  exact ⟨fun e => e ▸ w.tendsto x, tendsto_nhds_unique (w.tendsto x)⟩

variable {x} {y : ∀ i, (g i).world} (s t : ∀ i, Sb (x i)) (f : ∀ i, Mor (x i) (y i))

lemma cut_le :
    w.air.cut s ≤ w.air.cut t ↔
      Tendsto (fun i => w.price i ((s i).defect (t i))) U.f (𝓝 0) := by
  let ⟨e⟩ := w.air.defect_iso s t
  rw [Fog.le_iff_defect, ← Fog.ν_eq_zero, ← w.flat.ν_iso e, Fog.ν_eq_zero,
    w.isZero]

variable {s t f}

lemma cut_mono (h : ∀ᶠ i in U.f, s i ≤ t i) : w.air.cut s ≤ w.air.cut t :=
  (w.cut_le ..).mpr (tendsto_const_nhds.congr'
    (h.mono fun _ hi => (w.price_zero ((Fog.le_iff_defect ..).mp hi)).symm))

lemma cut_congr (h : ∀ᶠ i in U.f, s i = t i) : w.air.cut s = w.air.cut t :=
  le_antisymm (w.cut_mono (h.mono fun _ hi => hi.le)) (w.cut_mono (h.mono fun _ hi => hi.ge))

lemma map_monic (h : ∀ᶠ i in U.f, (f i).Monic) : (w.air.map f).Monic := by
  rw [Mor.monic_iff_ker, ← Fuse.cut_ker, ← Fuse.cut_bot]
  exact w.cut_congr (h.mono fun _ hi => Mor.monic_iff_ker.mp hi)

lemma map_epic (h : ∀ᶠ i in U.f, (f i).Epic) : (w.air.map f).Epic := by
  rw [Mor.epic_iff_range, ← Fuse.cut_range, ← Fuse.cut_top]
  exact w.cut_congr (h.mono fun _ hi => Mor.epic_iff_range.mp hi)

lemma map_isIso (h : ∀ᶠ i in U.f, (f i).IsIso) : (w.air.map f).IsIso :=
  Mor.isIso_iff.mpr ⟨w.map_monic (h.mono fun _ hi => hi.monic),
    w.map_epic (h.mono fun _ hi => hi.epic)⟩

lemma map_zero (h : ∀ᶠ i in U.f, f i = 0) : w.air.map f = 0 := by
  have e : (w.air.map f).range = ⊥ := by
    rw [← Fuse.cut_range, ← Fuse.cut_bot]
    exact w.cut_congr (h.mono fun _ hi => by rw [hi, Mor.range_zero])
  apply Mor.ext; intro x
  have hx : w.air.map f x ∈ (w.air.map f).range := ⟨x, rfl⟩
  simpa [e] using hx

lemma map_congr {f' : ∀ i, Mor (x i) (y i)} (h : ∀ᶠ i in U.f, f i = f' i) :
    w.air.map f = w.air.map f' := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← Fuse.map_neg, ← Fuse.map_add]
  exact w.map_zero (h.mono fun _ hi => by rw [hi, add_neg_cancel])

end Knit
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.AF.Image
public import OAI.NumberTheory.Langlands.AF.IsEquiv.RecoveredLen
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.SplitExact

/-!
The active category of wires, retaining literal tensor shorthands.
`W.on` sends a wire in; `W.off` reads out the underlying wire.
`W.enter m` enters the full stock, stored via move m.

When W is sound this category is abelian and measured, and all functors
out of it are exact. One can use the wired category to avoid particular
choices of tensor indices (wire proxies) when there are multiple reserves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

/-- Wires in K with active arrows. -/
@[instance_reducible] def wired : Ac := W.F.Image

/-- Use a wire. -/
@[instance_reducible] def «on» : AF K W.wired := W.F.toImage

/-- The underlying wire. -/
@[instance_reducible] def off (X : W.wired) : K := X

theorem off_on (X) : W.off (W.on X) = X := rfl
theorem on_off (X) : W.on (W.off X) = X := rfl

/-- Use the ambient wires. -/
@[instance_reducible] def realize : AF W.wired W.C := W.F.fromImage

instance : QLinear W.wired where
  isIso_nsmul_aid X n h := by
    obtain ⟨i,e,f⟩ := QLinear.isIso_nsmul_aid (W.realize X) n h
    exact ⟨i,e,f⟩

/-- Rename arrows. -/
@[instance_reducible] def rename (m : S.Move) : AF W.wired W.wired where
  obj X := X
  map {X Y} f := W.stored.move m (X := W.off X) (Y := W.off Y) f
  map_aid X := W.stored.move_aid m (W.off X)
  map_seq {X Y Z} f g := W.stored.move_seq m (X := W.off X) (Y := W.off Y) (Z := W.off Z) f g
  map_add {X Y} f g := W.stored.move_add m (X := W.off X) (Y := W.off Y) f g

/-- Realize with arrows stored in the given reserve. -/
@[instance_reducible] def enter (m : S.Move) : AF W.wired W.C := (W.rename m).seq W.realize

variable [W.Sound]

theorem equivalence : W.realize.IsEquiv :=
  ⟨W.F.fromImage_full, W.F.fromImage_faithful, W.essSurj⟩

instance : Abel W.wired := W.equivalence.recovered

instance : Measured W.wired := W.equivalence.recoveredMeasured

theorem len_wired (X : W.wired) : len _ X = W.rank (W.off X) :=
  W.len_eq _

theorem split_wired {X Y : W.wired} (f : Mor X Y) (hf : f.Epic) : f.SplitEpi :=
  Sound.split (W.realize.map f) hf

theorem exact_wired {D : Ac} [Abel D] (F : AF W.wired D) : F.Exact :=
  F.exact_of_all_epi_split W.split_wired

theorem realize_scales : W.realize.Scales 1 :=
  AF.scales_one_iff.mpr ⟨W.exact_wired _, fun _ => rfl⟩

theorem rename_scales (m) : (W.rename m).Scales 1 :=
  AF.scales_one_iff.mpr ⟨W.exact_wired _, fun _ => rfl⟩

theorem enter_scales (m) : (W.enter m).Scales 1 :=
  AF.scales_one_iff.mpr ⟨W.exact_wired _, fun _ => rfl⟩

theorem rich_wired {X Y : W.wired} (h : len _ X = len _ Y) : Nonempty (IsoA X Y) := by
  obtain ⟨e⟩ := Sound.rich (X := W.realize X) (Y := W.realize Y) h
  exact ⟨W.F.imageIso e⟩

theorem avail_wired (r : ℝ) (h : 0 ≤ r) : ∃ X : W.wired, len _ X = r := by
  obtain ⟨X,e⟩ := Sound.avail (W := W) r h
  exact ⟨W.on X, (W.len_wired _).trans e⟩

end OAI.NumberTheory.Langlands.Stock

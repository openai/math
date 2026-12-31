module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes.Level
public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.HilbRep.Representation

/-! Fixed Hom and level law for harmonic representations, P6 `ze:level`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes

open Function Filter TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G]
  (H : HilbRep (TimeGroup G)) (q : LieQuotient G)

abbrev proj := TimeGroup.map q.proj

def Fixed (v : H) : Prop :=
  ∀ g ∈ (proj q).toMonoidHom.ker, H.rep g v = v

/-- Fixed-level Hom comparison; the maps and their metric on both sides are
via inclusion in operators from X to H. Thus compatibility with refinement
uses just identity. The action on fixed values is by any lift. X arbitrary,
so in particular the extension of any compact-part representation of q to
any frequency. -/
structure FixedHom : Prop where
  onto : Surjective (proj q)
  descends {v : H} (hv : Fixed H q v) (g g') (he : proj q g = proj q g') :
    H.rep g v = H.rep g' v
  preserves (g) {v : H} (hv : Fixed H q v) : Fixed H q (H.rep g v)
  hom (X : URep (TimeGroup q.G)) (s) (hs : RightInverse s (proj q)) :
    {f : X.Space →ₗ[ℂ] H | ∀ g v, f (X.act (proj q g) v) = H.rep g (f v)} =
    {f | (∀ v, Fixed H q (f v)) ∧ ∀ h v, f (X.act h v) = H.rep (s h) (f v)}

structure LevelResult : Prop where
  members (F : TensorFamily G) (V : URep G) :
    F.mem V.cl ↔ ∃ W, URep.comp W F.projection = V
  levels (F : TensorFamily G) (s : Finset (URep G)) (hs : ∀ V ∈ s, F.mem V.cl) :
    ∃ q : ℕ → LieQuotient G, Monotone q ∧
      (∀ i, F.kernel ≤ (q i).kernel) ∧
      (∀ r : LieQuotient G, F.kernel ≤ r.kernel → ∀ᶠ i in atTop, r ≤ q i) ∧
      ∀ V ∈ s, (q 0).kernel ≤ V.ρ.ker
  fixed (q : LieQuotient G) : FixedHom H q

private lemma descends {v : H} (hv : Fixed H q v) (g g') (he : proj q g = proj q g') :
    H.rep g v = H.rep g' v := by
  have h : proj q (g⁻¹ * g') = 1 := by simp [he]
  calc
    _ = H.rep g (H.rep (g⁻¹ * g') v) := by rw [hv _ h]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

theorem fixedHom : FixedHom H q where
  onto := by
    rintro ⟨t, k⟩
    obtain ⟨x, rfl⟩ := q.proj_surjective k
    exact ⟨(t, x), rfl⟩
  descends := descends H q
  preserves g _ hv k hk := by
    change proj q k = 1 at hk
    rw [← Module.End.mul_apply, ← map_mul]
    exact descends H q hv _ _ (by rw [map_mul, hk, one_mul])
  hom X s hs := by
    refine (fixed_hom (proj q).toMonoidHom s hs X.act H.rep).trans ?_
    ext f
    exact and_congr_left fun _ => ⟨fun h v g hg => h g hg v, fun h g hg v => h v g hg⟩

theorem levelResult [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] :
    LevelResult H :=
  ⟨fun F => F.members, fun F => F.cofinal, fixedHom H⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes

module

public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.LabelTensor
import OAI.NumberTheory.Langlands.Meter.MulBasic

/-!
# Porting splittings through a stencil

For seed elimination we want to transfer labels despite not having an
actual embedding on cuts. We need only a correspondence on cells,
preserving bounded lattice diamonds and rank. To transfer splittings
we keep cells of the unary label and its two-copy pair; preservation of
cylinder equations guarantees consistency.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
open Meter

variable {C : Ac} [Tensor C] {S T : WireSys C}

structure IsStencil (R : ∀ {X}, S.pred X → T.pred X → Prop) : Prop where
  mass (X) : S.mass X = T.mass X
  rank {X} {x : S.pred X} {y} : R x y → rk x = rk y
  diamond {X} {x y : S.pred X} {x' y' i j} :
    R x x' → R y y' → R (x ⊓ y) i → R (x ⊔ y) j → i = x' ⊓ y' ∧ j = x' ⊔ y'
  cyl {X Y} {x : S.pred X} {x' y} :
    R x x' → R (S.ten.cyl Y x) y → y = T.ten.cyl Y x'
  lcyl {X Y} {x : S.pred X} {x' y} :
    R x x' → R (S.ten.lcyl Y x) y → y = T.ten.lcyl Y x'


namespace IsStencil
variable {R : ∀ {X}, S.pred X → T.pred X → Prop} (h : IsStencil R) {X : C}
  {G : Type*} [MeasurableSpace G]

include h

theorem label {m : S.Label X G}
    (hm : ∀ d, MeasurableSet d → ∃ y, R (m.cell d) y) :
    ∃ n : T.Label X G, ∀ d, R (m.cell d) (n.cell d) := by
  choose! c hc using hm
  have he : c ∅ = ⊥ := by
    symm
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [← h.rank (hc _ .empty), cell_empty]
    simp
  have hu : c Set.univ = ⊤ := by
    refine eq_of_le_of_rk_ge le_top ?_
    rw [← h.rank (hc _ .univ), cell_univ]
    exact (h.mass X).ge
  have hd {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      c (s ∩ t) = c s ⊓ c t ∧ c (s ∪ t) = c s ⊔ c t := by
    apply h.diamond (hc _ hs) (hc _ ht)
    · rw [← cell_inter _ hs ht]; exact hc _ (hs.inter ht)
    · rw [← cell_union _ hs ht]; exact hc _ (hs.union ht)
  refine ⟨ofCell c m.measure he hu (fun a b ↦ (hd a b).1)
    (fun a b ↦ (hd a b).2)
    (fun hs ↦ by rw [m.measure_apply hs, ← h.rank (hc _ hs)]; simp), fun d ↦ ?_⟩
  by_cases hy : MeasurableSet d
  · rw [cell_ofCell hy]; exact hc _ hy
  · rw [m.cell_not_meas hy, Meter.cell_not_meas _ hy, ← he, ← m.cell_empty]
    exact hc _ .empty


omit h in
private theorem cell_read {A : Type*} [MeasurableSpace A]
    {p : S.Label X A} {m : S.Label X G} {f} (hp : p.Read m f)
    {d} (hd : MeasurableSet d) :
    p.cell (f ⁻¹' d) = m.cell d := by
  rw [← hp.map_eq, cell_map _ hd]

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

theorem split (u : S.Label X G) (q : T.Label (X ⊗ₒ X) G)
    (hj : (u.cyl X).Joint (u.lcyl X))
    (hu : ∀ d, MeasurableSet d → ∃ y, R (u.cell d) y)
    (hp : ∀ d, MeasurableSet d → ∃ y, R ((u.pair u).cell d) y)
    (hq : ∀ d, MeasurableSet d → ∀ y, R (u.edge.cell d) y → q.cell d = y) :
    ∃ v, T.Splits X q v ∧ ∀ d, R (u.cell d) (v.cell d) := by
  obtain ⟨v,hv⟩ := h.label hu
  obtain ⟨w,hw⟩ := h.label hp
  have hl : w.Read (v.cyl X) Prod.fst := by
    refine ⟨measurable_fst, Meter.ext fun d hd ↦ ?_⟩
    rw [cell_map _ hd]
    apply h.cyl (hv d)
    have he := hw (Prod.fst ⁻¹' d)
    rw [Meter.pair, cell_read hj.left hd] at he
    exact he
  have hr : w.Read (v.lcyl X) Prod.snd := by
    refine ⟨measurable_snd, Meter.ext fun d hd ↦ ?_⟩
    rw [cell_map _ hd]
    apply h.lcyl (hv d)
    have he := hw (Prod.snd ⁻¹' d)
    rw [Meter.pair, cell_read hj.right hd] at he
    exact he
  refine ⟨v, Meter.ext (fun d hd ↦ hq d hd _ ?_), hv⟩
  unfold edge cross
  rw [← cell_read (hl.mul hr.inv) hd, ← cell_read (hj.left.mul hj.right.inv) hd]
  exact hw _

end IsStencil
end OAI.NumberTheory.Langlands.WireSys

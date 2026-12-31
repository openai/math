module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Mask operations

Specialization and reads use many direct splittings, particularly
by orbit and location masks. Some binary splitting lemmas and
basic consequences of `Seat.Generic`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

section Halves
variable {L : Type*} [Lattice L] {x y a b : L}

/-- A cut splits by two pieces. -/
def Halves (x a b : L) : Prop := x ⊓ a ⊔ x ⊓ b = x

namespace Halves

theorem symm (h : Halves x a b) : Halves x b a :=
  (sup_comm _ _).trans h

theorem of_pieces {u v : L} (hu : u ≤ a) (hv : v ≤ b) : Halves (u ⊔ v) a b :=
  le_antisymm (sup_le inf_le_left inf_le_left) (sup_le_sup
    (le_inf le_sup_left hu) (le_inf le_sup_right hv))

theorem mono (h : Halves x a b) {c d} (ha : a ≤ c) (hb : b ≤ d) :
    Halves x c d :=
  (show x ⊓ a ⊔ x ⊓ b = x from h) ▸
    of_pieces (inf_le_right.trans ha) (inf_le_right.trans hb)

variable [OrderBot L]

theorem left [IsModularLattice L] (hd : Disjoint a b)
    {u v} (hu : u ≤ a) (hv : v ≤ b) :
    (u ⊔ v) ⊓ a = u := by
  rw [sup_inf_assoc_of_le _ hu, (hd.symm.mono_left hv).eq_bot, sup_bot_eq]

variable [Ranked L]

theorem iff_rank (hd : Disjoint a b) :
    Halves x a b ↔ rk (x ⊓ a) + rk (x ⊓ b) = rk x + rk (⊥ : L) := by
  rw [← rk_sup_add_rk_inf, (hd.mono inf_le_right inf_le_right).eq_bot, add_left_inj]
  exact ⟨congrArg _, fun h => eq_of_le_of_rk_ge
    (sup_le inf_le_left inf_le_left) h.ge⟩

omit [OrderBot L] [Ranked L] in
theorem sup_left_aux (hx : Halves x a b) (hy : Halves y a b) :
    (x ⊓ a ⊔ y ⊓ a) ⊔ (x ⊓ b ⊔ y ⊓ b) = x ⊔ y := by
  rw [sup_sup_sup_comm]
  exact congrArg₂ _ hx hy

omit [OrderBot L] [Ranked L] in
theorem sup (hx : Halves x a b) (hy : Halves y a b) :
    Halves (x ⊔ y) a b := by
  rw [← hx.sup_left_aux hy]
  exact of_pieces (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

theorem cut_sup (hx : Halves x a b) (hy : Halves y a b) (hd : Disjoint a b) :
    (x ⊔ y) ⊓ a = x ⊓ a ⊔ y ⊓ a := by
  rw [← hx.sup_left_aux hy]
  exact left hd (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

theorem inf (hx : Halves x a b) (hy : Halves y a b) (hd : Disjoint a b) :
    Halves (x ⊓ y) a b := by
  have ha := rk_sup_add_rk_inf (x ⊓ a) (y ⊓ a)
  have hb := rk_sup_add_rk_inf (x ⊓ b) (y ⊓ b)
  rw [← hx.cut_sup hy hd, inf_inf_inf_comm, inf_idem] at ha
  rw [← hx.symm.cut_sup hy.symm hd.symm, inf_inf_inf_comm, inf_idem] at hb
  apply (iff_rank hd).mpr
  linarith [(iff_rank hd).mp hx, (iff_rank hd).mp hy,
    (iff_rank hd).mp (hx.sup hy), rk_sup_add_rk_inf x y]

end Halves
end Halves

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky}
variable {F G H : Profile K.G} {s : Set K.Z}

theorem mass_le (h : F.toFun ≤ᵐ[K.κ] G) : F.mass ≤ G.mass :=
  integral_mono_ae F.integrable G.integrable h

theorem restrict_le (F : Profile K.G) (hs : MeasurableSet s) :
    (F.restrict hs).toFun ≤ᵐ[K.κ] F :=
  Filter.Eventually.of_forall fun z => by by_cases h : z ∈ s <;> simp [h]

theorem mass_both (f : F.toFun ≤ᵐ[K.κ] H) (g : G.toFun ≤ᵐ[K.κ] H) :
    (F ⊔ G).mass ≤ H.mass :=
  mass_le ((f.and g).mono fun _ ⟨f, g⟩ => sup_le f g)

theorem overlap (le : G.toFun ≤ᵐ[K.κ] F) (hs : MeasurableSet s) :
    (G ⊓ F.restrict hs).toFun =ᵐ[K.κ] G.restrict hs := by
  filter_upwards [le] with z hz
  by_cases h : z ∈ s <;> simp [h, hz]

variable {S : Seat R K} (g : S.Generic)
variable {C : R.Bundle} {w : ℝ} {x y : S.Ecut C w}

theorem Split.halves (h : S.Split C F w x) (hs : MeasurableSet s) :
    Halves x (S.slot C w (F.restrict hs)) (S.slot C w (F.restrict hs.compl)) :=
  h _ _

namespace Generic
include g

theorem slot_congr (hw : 0 ≤ w) (h : F.toFun =ᵐ[K.κ] G) :
    S.slot C w F = S.slot C w G :=
  (g.slot_mono C hw h.le).antisymm (g.slot_mono C hw h.ge)

theorem slot_disjoint (hw : (F ⊔ G).mass ≤ w)
    (h : ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0) :
    Disjoint (S.slot C w F) (S.slot C w G) := by
  have hw₀ := (F ⊔ G).mass_nonneg.trans hw
  rw [disjoint_iff, ← g.slot_inf C hw, ← g.slot_bot C hw₀]
  apply g.slot_congr hw₀
  filter_upwards [h] with z hz
  rcases hz with hz | hz <;> simp [hz]

theorem slot_mask_disjoint (hw : F.mass ≤ w) (hs : MeasurableSet s) :
    Disjoint (S.slot C w (F.restrict hs)) (S.slot C w (F.restrict hs.compl)) := by
  apply g.slot_disjoint ((mass_both (restrict_le ..) (restrict_le ..)).trans hw)
  exact Filter.Eventually.of_forall fun z => by by_cases h : z ∈ s <;> simp [h]

theorem slot_mask_sup (hw : 0 ≤ w) (F : Profile K.G) (hs : MeasurableSet s) :
    S.slot C w (F.restrict hs) ⊔ S.slot C w (F.restrict hs.compl) = S.slot C w F := by
  rw [← g.slot_sup C hw]
  apply congrArg
  ext z
  by_cases h : z ∈ s <;> simp [h]

theorem split_slot (hw : 0 ≤ w) (F : Profile K.G) :
    S.Split C F w (S.slot C w F) := by
  intro s hs
  rw [inf_eq_right.mpr (g.slot_mono C hw (restrict_le F hs)),
    inf_eq_right.mpr (g.slot_mono C hw (restrict_le F hs.compl)), g.slot_mask_sup hw]

theorem le_of_split (hw : 0 ≤ w) (h : S.Split C F w x) : x ≤ S.slot C w F := by
  rw [← h _ MeasurableSet.univ]
  exact sup_le (inf_le_right.trans (g.slot_mono _ hw (restrict_le ..)))
    (inf_le_right.trans (g.slot_mono _ hw (restrict_le ..)))

theorem recast_mask (hw : F.mass ≤ w) (le : G.toFun ≤ᵐ[K.κ] F)
    (hx : x ≤ S.slot C w G) (hs : MeasurableSet s) :
    x ⊓ S.slot C w (F.restrict hs) = x ⊓ S.slot C w (G.restrict hs) := by
  rw [← g.slot_congr (F.mass_nonneg.trans hw) (overlap le hs),
    g.slot_inf _ ((mass_both le (restrict_le ..)).trans hw),
    ← inf_assoc, inf_eq_left.mpr hx]

theorem recast_split (hw : F.mass ≤ w) (le : G.toFun ≤ᵐ[K.κ] F)
    (hx : x ≤ S.slot C w G) :
    S.Split C F w x ↔ S.Split C G w x := by
  unfold Split
  simp_rw [g.recast_mask hw le hx]

theorem split_widen (hw : F.mass ≤ w) (le : G.toFun ≤ᵐ[K.κ] F) (h : S.Split C G w x) :
    S.Split C F w x :=
  (g.recast_split hw le (g.le_of_split (F.mass_nonneg.trans hw) h)).mpr h

theorem split_inf (hw : F.mass ≤ w) (hx : S.Split C F w x) (hy : S.Split C F w y) :
    S.Split C F w (x ⊓ y) :=
  fun _ hs => (hx.halves hs).inf (hy.halves hs) (g.slot_mask_disjoint hw hs)

theorem mask_sup (hw : F.mass ≤ w) (hx : S.Split C F w x)
    (hy : S.Split C F w y) (hs : MeasurableSet s) :
    (x ⊔ y) ⊓ S.slot C w (F.restrict hs) =
      (x ⊓ S.slot C w (F.restrict hs)) ⊔ (y ⊓ S.slot C w (F.restrict hs)) :=
  (hx.halves hs).cut_sup (hy.halves hs) (g.slot_mask_disjoint hw hs)

theorem rk_slot' (hw : F.mass ≤ w) :
    rk (S.slot C w F) = F.mass * C.rank := by
  rw [g.rk_slot C (F.mass_nonneg.trans hw), min_eq_left hw]

end Generic

theorem Split.sup (hx : S.Split C F w x) (hy : S.Split C F w y) :
    S.Split C F w (x ⊔ y) :=
  fun _ hs => (hx.halves hs).sup (hy.halves hs)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

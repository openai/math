module
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.SnowIce

/-!
# Cells of a winter schedule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

open Quilt Probe

abbrev field (v : Viewer M) := Yard H.st.U v ⊤ g.wide
abbrev widen (v : Viewer M) := Quilt.widen H.st.U v H.region g.incl


lemma white {x : Col → ℚ} (hs : H.st.F.supports x)
    (y : A → ℚ) (le : -A.extend y ≤ x) (lt : ∀ i : A, -y i < x i)
    (sub : A ⊆ H.st.F) (slots : A.slots = H.st.F.slots) :
    H.st.F.White (x + A.extend y) := by
  refine ⟨hs.add (fun a h => A.supports_extend y a (fun b => h (sub b))),
    neg_le_iff_add_nonneg.mp le,?_⟩
  rw [← slots]
  intro j h
  obtain ⟨⟨j,k⟩,a,rfl⟩ := Finset.mem_image.mp h
  let i : A := ⟨_,a⟩
  exact ⟨k,show 0 < x i + A.extend y i by rw [Face.extend_val]; exact neg_lt_iff_pos_add.mp (lt i)⟩

lemma white_seed {x} (h : g.s.inv x)
    (y : A → ℚ) (le : r.floor ≤ y) :
    H.st.F.White (x.width + A.extend y) :=
  white (g.s.good x h).width.supports _ ((neg_le_neg (A.extend_mono le)).trans
    (g.full.range _ h)) (fun i => lt_of_le_of_lt (neg_le_neg (le i)) (g.room _ h i))
      g.sub g.slots

lemma white_chip (d : Gap r n) {k} (j : Fin k) (y : A → ℚ)
    (lt : ∀ i : A, mid d i < y i) :
    H.st.F.White ((g.chip d j).width + A.extend y) :=
  white (g.good _ (.inr ⟨_,d,_,j,rfl⟩)).width.supports _
    (neg_le_neg (A.extend_mono (fun i => (lt i).le)))
    (fun i => neg_lt_neg (by rw [show z d i = mid d i from A.extend_val ..]; exact lt i)) g.sub g.slots

/-- Good at those spots where the resulting width is positive. -/
def crop (v : Viewer M) (d : A → ℕ) : Crop d r (g.widen v) where
  cell n x := g.Cell n x.grain
  good x t := H.st.F.White (x.grain.width + A.extend t.level)
  seed x t := g.white_seed x.grown _ t.2.1
  top x t h := by
    rcases x with ⟨x,b|⟨n,m,_,j,rfl⟩⟩
    · exact g.white_seed b _ t.2.1
    · exact g.white_chip m j _ (fun i =>
        (mid_lt m i).trans_le ((r.center_lt _ i).le.trans (h i)))
  early := by
    rintro n ⟨x,_⟩ ⟨m,_,j,(h : x = _)⟩
    subst x
    choose p lo hi using fun i => exists_between (mid_lt m i)
    exact ⟨p,hi,fun t h => g.white_chip m j _ (fun i => (lo i).trans_le (h i))⟩

lemma order (n) (x : g.field v) (h : g.Cell n x.grain) (y : g.field v)
    (e : (∃ j, j < n ∧ g.Cell j y.grain) ∨ ∃ z, (g.widen v).obj z = y) :
    x.Forward y := by
  obtain ⟨d,k,j,h⟩ := h
  have low : -c r n ≤ y.grain.width := by
    rcases e with ⟨p,b,a,_,i,h⟩ | ⟨z,rfl⟩
    · rw [h]; exact neg_le_neg ((z_max a).trans (c_mono _ b))
    · exact (neg_le_neg (floor_c r n)).trans (g.full.range _ z.grown)
  filter_upwards [(g.good _ y.grown).width.le, g.chip_w d j] with i l hx
  rw [h,hx]
  exact (neg_le_neg (z_min d)).trans (low.trans l)

instance (s : Site H) : Countable (Yard H.st.U v H.region s.inv) := by
  have : Countable {x // x ∈ Set.ofPred s.inv} := s.small.to_subtype
  exact Function.Injective.countable
    (f := fun x => (⟨x.grain,x.grown⟩ : Set.ofPred s.inv)) (fun _ _ h => Yard.ext (congr_arg Subtype.val h))

end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

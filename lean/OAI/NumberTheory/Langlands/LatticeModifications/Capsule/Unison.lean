module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CouponFilm
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Shelf
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Both

/-! # Constant unison coupon -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands
open scoped Ac
open Filter

universe u
variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*}
  (c : Capsule C sites) (hc : c.Valid U) (v : Viewport U)
  (x : ∀ i, sites i)
  (same : ∀ i y, c.cut i y = c.cut i (x i))
  (one : ∀ i, rk (c.cut i (x i)) = c.unit i)
include x same one

lemma sell_unison {h : ℝ} (hh : 0 ≤ h) :
    ∃ a, c.Sold hc v Set.univ h a ∧ rk a = h := by
  let l i : Finset (sites i) := {x i}
  have ok : c.ListOK U Set.univ l :=
    ⟨hc.mass_le.imp fun _ k => by simpa [l], .of_forall (fun _ _ _ => trivial)⟩
  obtain ⟨a,q⟩ := ok.has_quote hc v h
  have tr i : c.trays v l h i = c.item v i (x i) h := by simp [trays,l]
  have snug : c.Snug v Set.univ h (c.trays v l h) := by
    intro ε he
    refine .of_forall fun i y _ => ?_
    rw [tr,item,item,same i y,gap_eq_zero.mpr le_rfl]
    exact mul_nonneg he.le (mul_nonneg (v.width_pos i).le (c.mass_pos i).le)
  refine ⟨a,(snug.paid hc q.shows).sold
    (fun ε he => ⟨_,_,q,by rwa [gap_eq_zero.mpr le_rfl]⟩),?_⟩
  refine tendsto_nhds_unique q.shows.tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [v.wide h] with i w
  rw [tr,item,rk_genTail_of_le w,one,max_eq_left (mul_nonneg (v.width_pos i).le hh)]
  rw [eq_div_iff ((c.sound v).scale_pos i).ne']
  change _ * (v.width i * c.unit i) = _
  ring

public lemma shelf_unison [U.CI] :
    (c.book hc v).book.surface.Shelf Set.univ 1 := by
  rw [← U.sees_univ]
  refine ⟨OrderSheet.rich_of_covers fun h => ?_,(U.isClopen_sees _).isOpen,?_⟩
  · rcases le_total 0 h with hh|hh
    · obtain ⟨a,s,_⟩ := sell_unison c hc v x same one hh
      exact ⟨a,s.covers⟩
    · exact ⟨⊥,Surface.covers_free _ (fun _ _ => hh)⟩
  · intro h hh
    obtain ⟨a,s,k⟩ := sell_unison c hc v x same one hh
    rw [mul_one,s.env]
    exact k

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule

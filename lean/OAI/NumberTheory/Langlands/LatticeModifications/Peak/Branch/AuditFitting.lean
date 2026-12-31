module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Knot.JointRead
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.Price.Vertical
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Fitting the primary face
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Branch
open Lab DG

variable {ι σ : Type} {S : Test ι} {L : Lab σ} {b : Branch S L} {D : ℕ}

lemma Tied.fitting [BUP.Law] {z k} (t : b.Tied z k) :
    b.Fits (fun M f => (b.spot z M f).price) where
  display M N c d F g f₁ f₂ X p := by
    obtain ⟨_,o,i⟩ := t.display M N c d F 1
      (DMap.shows_one.mpr (g.of_iso (DMap.hMk F).symm)) f₁ f₂
    exact ((DMap.shows_one.mp o.shows).r p _).symm.trans
      (Price.r_iso _ _ (i X).some)
  ul M c K h f g X p := (t.joint M c K h f g X).read_r p

lemma Audit.anyCap [Price.InitialAPI] (a : b.Audit D) {z} (hz : z ∈ L.tube) :
    ∃ k, b.Cap z k := by
  obtain ⟨k,g⟩ := a.cap
  obtain ⟨s,hs,fit⟩ := (mem_tube.mp hz).exists_fitsC (L.base-z)
  have r := a.safe.fitsC_im fit hs.le
  rw [Route.lin_sub] at r
  exact ⟨_,hz,mul_nonneg g.nonneg (Real.exp_pos (6*D*(1+s))).le,fun M c f X =>
    (g.funds M c f X).trans
      ((mul_le_mul_of_nonneg_left ((a.bench M c f).fare_cost
        (a.safe.maps_closed (L.tube_subset_ctube hz))
        (a.safe.maps_closed (L.tube_subset_ctube g.spot)) hs.le r X)
        g.nonneg).trans_eq (mul_assoc ..).symm)⟩

lemma primary_spot {H} (h : L.Pos (qr H)) {z : ℂ} (hz : 0 < z.im) :
    z • rc (qr H) ∈ L.tube := by simpa [mem_tube,im_smul] using h.smul hz

lemma Audit.face_stock (a : b.Audit D) (M) (c : M.price.Complete) (f) :
    ((office S M f).deferCat L b.route).Stock D :=
  have := a.face
  have := a.source
  Venue.stock_deferCat (a.bench M c f) a.safe

lemma Audit.access [BookLaw] (a : b.Audit D) {H} (h : L.Pos (qr H))
    (M) (c : M.price.Complete) (f) (z : ℂ) (hz : 0 < z.im) :
    ∃ k, (b.primary H M f Complex.I).Close (b.primary H M f z) k := by
  have v := (a.face_stock M c f).inPrint.bench
  have hp : L.Pos (im 0 + qr H) := by simpa
  have r := (v.slice_initial L.zero_mem_ctube h.nn hp).toVertical
    (v.slice_poly L.zero_mem_ctube h.nn hp).isPolyOn (Nat.cast_nonneg _)
  simp only [zero_add] at r
  exact ⟨_,r.close (by simp) hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Branch

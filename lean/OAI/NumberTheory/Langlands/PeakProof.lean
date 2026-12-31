module

public import OAI.NumberTheory.Langlands.ProbePeak
import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.Price.SumPrice.VertexSum
import OAI.NumberTheory.Langlands.Price.VertexSharp
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.DG.SeqPointwise
import OAI.NumberTheory.Langlands.Price.SeqConv
import OAI.NumberTheory.Langlands.Price.SeqMap

/-!
# Pointwise completeness criterion

Completeness on diagrams follows by pointwise summit construction.
Together with pointwise box cuts, this gives the input to Kronecker
pricing.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open _root_.CategoryTheory Filter Topology DG

variable {K : Shape} {A : DGCat.{0}} [Stable A]
  {P : Price (K ⤇ A).triCat} {Q : Price A.triCat}
  (b : ∀ v, P.MapBounded Q (vert A v).h) (h : P.Peaks Q)

private lemma Peaks.cost (h : P.Peaks Q) {X Y : ℕ → Diag K A} (f : ∀ n, X n ⟶ Y n)
    (z : ∀ v, Tendsto (fun n => Q.cost (atV (f n) v)) atTop (𝓝 0)) :
    Tendsto (fun n => P.cost (f n)) atTop (𝓝 0) := by
  apply h
  intro v
  refine (z v).congr' (Eventually.of_forall (fun n => ?_))
  exact Q.cost_map (vert A v).exact _

include b h

private lemma direct (q : Q.DirectComplete) : P.DirectComplete := by
  rw [directComplete_iff_seq]
  intro X s
  have m (v) := s.post (b v)
  obtain ⟨Y,f,w⟩ := seq.exists_colim_pointwise (X := X) (by
    intro v; obtain ⟨Z,g,c⟩ := q.seqConv (m v); exact ⟨Z,g,c.isColim q⟩)
  refine ⟨Y,f,(seq.isColim_pointwise w).isConst,s.bounded,h.cost _ ?_⟩
  intro v
  have z := (((m v).conv_iff q).mpr (w v)).error
  simp only [atV_post] at z
  exact z

private lemma inverse (q : Q.InverseComplete) : P.InverseComplete := by
  rw [inverseComplete_iff_twr]
  intro X s
  have m (v) := s.post (b v)
  obtain ⟨Y,f,w⟩ := twr.exists_lim_pointwise (X := X) (by
    intro v; obtain ⟨Z,g,c⟩ := q.twrConv (m v); exact ⟨Z,g,c.isLim q⟩)
  refine ⟨Y,f,(twr.isLim_pointwise w).isConst,s.bounded,h.cost _ ?_⟩
  intro v
  have z := (((m v).conv_iff q).mpr (w v)).error
  simp only [atV_post] at z
  exact z

omit b h in
public theorem diagPeakAPI : DiagPeakAPI where
  complete q b h := ⟨direct b h q.directComplete, inverse b h q.inverseComplete⟩

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.Probe.Lamp

open _root_.CategoryTheory Limits Filter Topology DG

lemma unscale {D : TriCat.{0}} (P : Price D) {k} (pos : 0 < k) (m : ℝ) :
    (P.scale k m).MapBounded P (𝟭 _) where
  phase := ⟨_, (P.disp_scale k m).symm.strict.sends⟩
  mass := ⟨k⁻¹, fun X => by rw [P.scale_mass pos, inv_mul_cancel_left₀ pos.ne']; rfl⟩

variable {A : DGCat.{0}} [Stable A]

abbrev screen (j : ℤ) : (cat ℤ (one 1) A).triCat ⥤ A.triCat := see (pt j)

lemma exact' (j : ℤ) : TriCat.Exact (screen (A := A) j) := eval_exact ..

lemma triangle' [RectangleAPI.{0}] (X : (cat ℤ (one 1) A).Obj) (j : ℤ) :
    A.triCat.ext ((screen j).obj X) ((screen (j+1)).obj X ⊞ (screen (j+1)).obj X)
      ((screen (j+2)).obj X) := by
  have a (t : ℤ) : reseat 0 () t = pt t := funext (fun () => reseat_here ..)
  have t := RectangleAPI.law X 0 () j (j+1) (j+1) (j+2) (by omega) (by omega) (by omega)
  simp only [a] at t
  exact t

lemma blink' [OrchidAPI.{0}] (X : (cat ℤ (one 1) A).Obj) (j : ℤ) :
    ∃ L R, (cat ℤ (one 1) A).triCat.ext L X R ∧ IsZero ((screen j).obj L) ∧
      IsZero ((screen (j+1)).obj R) := by
  obtain ⟨L,η,f,o,_,h⟩ := peel X (pt (j+1))
  obtain ⟨R,_,t⟩ := (cat ℤ (one 1) A).triCat.cone f
  refine ⟨L,R,t.ext,o.zero (fun _ => le_rfl) ?_,(exact' _ t).iso₁_iff.mp h⟩
  exact fun g => (not_le_of_gt (show j < j+1 by omega)) (g ())

abbrev eyes (j : ℤ) := duo (screen (A := A) j) (screen (j+1))

omit [Stable A] in
lemma two (j : ℤ) (p : (Unit → ℤ) → Prop) :
    (∀ x ∈ box (one 1) (pt j), p x) ↔ p (pt j) ∧ p (pt (j+1)) := by
  have z : j ≤ j+1 := by omega
  refine ⟨fun h => ⟨h _ (fun _ => ⟨le_rfl,z⟩),h _ (fun _ => ⟨z,le_rfl⟩)⟩, ?_⟩
  rintro ⟨l,r⟩ x hx
  rw [show x = pt (x ()) by funext; rfl]
  have : j ≤ x () ∧ x () ≤ j+1 := hx ()
  rcases show x () = j ∨ x () = j+1 by omega with s|s <;> rwa [s]

variable (j : ℤ) (P : Price A.triCat) (k : Bool → ℝ) (m : ℝ)

abbrev Joint (Q : Price (cat ℤ (one 1) A).triCat) :=
  Q.SumPrice (D := fun _ => A.triCat) (fun i => P.scale (k i) m) (eyes j)

lemma joint [BoxedAPI] : ∃ Q, Joint j P k m Q := by
  obtain ⟨S,h,l⟩ := (BoxedAPI.boxed (one 1) A).cuts (pt j) P.toCuts
  have H (p X) :
      S.High (p-m) X ↔ ∀ i, (P.scale (k i) m).High p ((eyes j i).obj X) := by
    rw [h,two,Bool.forall_bool,P.scale_high,P.scale_high]
    rfl
  have L (p X) :
      S.Low (p-m) X ↔ ∀ i, (P.scale (k i) m).Low p ((eyes j i).obj X) := by
    rw [l,two,Bool.forall_bool,P.scale_low,P.scale_low]
    rfl
  apply Price.exists_sumPrice
  · rintro (_|_) <;> exact exact' _
  · exact fun _ _ _ u v => S.orth ((H ..).mpr u) ((L ..).mpr v)
  · intro p X
    obtain ⟨Y,Z,a,b,c⟩ := S.exists_cut (p-m) X
    exact ⟨Y,Z,(H ..).mp a,(L ..).mp b,c⟩

variable {j P k m} {Q : Price (cat ℤ (one 1) A).triCat}

lemma complete [RectangleAPI.{0}] (s : Joint j P k m Q) (pos : ∀ i, 0 < k i)
    (pc : P.Complete) : Q.Complete := by
  let := Price.diagPeakAPI
  refine Price.Peaks.probe ?_ pc ?_
  · intro X z
    simp_rw [s.mass]
    rw [← Finset.sum_const_zero (s := Finset.univ (α := Bool))]
    refine tendsto_finsetSum _ (fun i _ => ?_)
    simp_rw [P.scale_mass (pos i)]
    have t : Tendsto (fun n => P.mass ((eyes j i).obj (X n))) atTop (𝓝 0) := by
      cases i
      · exact z (corner _ (pt j))
      · exact z (corner _ (pt (j+1)))
    simpa using t.const_mul (k i)
  · have a (i) : Q.MapBounded P (eyes j i) :=
      (s.mapBounded i).trans (unscale P (pos i) m)
    intro x
    rw [show x = pt (x ()) by funext; rfl]
    exact Price.MapBounded.propagate_integer (F := screen) triangle' j (a false) (a true) _

end OAI.NumberTheory.Langlands.Probe.Lamp

namespace OAI.NumberTheory.Langlands.Probe

open Lamp

public theorem lampAPI [RectangleAPI.{0}] [OrchidAPI.{0}] [BoxedAPI]
    [Price.Deformation] : LampAPI where
  lamp _ := {
    exact := exact'
    triangle := triangle'
    blink := blink'
    vertex := by
      intro j P pc k α pos ran
      obtain ⟨Q,s⟩ := joint j P k ((α true + α false)/2)
      refine Price.SumPrice.exists_vertex s (Lamp.complete s pos pc) pos ?_ ran
        (fun h X => ⟨h.mass_ge X,h.mass_le X⟩)
      have a := sub_nonneg.mp ran.1
      exact fun | false => ⟨a,le_rfl⟩ | true => ⟨le_rfl,a⟩
  }

end OAI.NumberTheory.Langlands.Probe

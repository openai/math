module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Capture
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Bundled
public import OAI.NumberTheory.Langlands.Price.GenAbstract

/-!
# Abstract sweeping assumptions suffice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG DG.seq
variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {A : Face} {D : DGCat.{0}} [Stable D]
variable (B : Crate A) (sub : A ⊆ H.st.F)
  (P : Price D.triCat) (j : Enh (cpx (Raw H v)) D)

/-- A full script cleared above the given width. -/
def Clear (w : Col → ℚ) (X : (Scripts (P.Pres j)).Obj) : Prop :=
  ∀ n, HighCells w (X.1.ob n)

/-- Can replace any input by an outward denominator clearing any requested
width (supported on the full face). -/
def Advances : Prop :=
  ∀ [Stable (Scripts (P.Pres j))]
    (c : ScriptCone (P.Pres j) j) (w : Col → ℚ), H.st.F.supports w →
    Reaches (C := (Scripts (P.Pres j)).triCat) (D := D.triCat)
      c.apex.h (Clear P j w)

/-- For the requested box and any script cleared above an interior width,
translate out by a denominator and realize the cut by an incoming box script.
Bound cell degrees by q subject to the payment rule at the negative of
the interior width. Extend denominator translation to other box scripts as
in `Captures`. -/
def Sweeps (θ : (Col → ℚ) → ℝ) : Prop :=
  ∀ [Stable (Scripts (P.Pres j))] [Stable (B.Bundle sub P j)]
    (c : ScriptCone (P.Pres j) j) (w : Col → ℚ), B.Core w →
    ∀ (p : ℝ) (q : ℤ), -(q : ℝ)-1 < p - θ (-w) →
    ∀ X, Clear P j w X →
      Captures (C := (Scripts (P.Pres j)).triCat)
        (B := (B.Bundle sub P j).triCat)
        P c.apex.h (B.spill sub P j).h p (B.Bright sub P j q) X

namespace Sweeps
variable {B sub P j} {θ : (Col → ℚ) → ℝ}

lemma can_pay (θ : (Col → ℚ) → ℝ) (w : Col → ℚ) (p : ℝ) :
    ∃ q : ℤ, -(q : ℝ)-1 < p - θ (-w) := by
  obtain ⟨q,h⟩ := exists_int_gt (θ (-w) - p)
  exact ⟨q,by linarith⟩

lemma lifts [Stable (Scripts (P.Pres j))]
    (s : Sweeps B sub P j θ) (dc : P.DirectComplete) (h : Advances P j)
    (c : ScriptCone (P.Pres j) j) :
    P.LiftsCuts (C := (Scripts (P.Pres j)).triCat) c.apex.h := by
  let : Stable (B.Bundle sub P j) :=
    DGCat.stable_full _ (B.stable_scripts _ dc)
  intro p X
  obtain ⟨w,hw⟩ := B.core_exists
  obtain ⟨W,g,hg,k⟩ := h c w (fun _ ne => hw.1 _ (ne <| sub ·)) X
  obtain ⟨q,hq⟩ := can_pay θ w p
  obtain ⟨_,f,hf,_ ,_,_,t,hi,lo⟩ := (s c w hw p q hq W k).cut
  exact ⟨_,_,_,⟨g ≫ f, by rw [Functor.map_comp]; infer_instance⟩,t,hi,lo⟩

-- Speed through defeq of bundled script categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma box (s : Sweeps B sub P j θ) (dc : P.DirectComplete)
    (h : Advances P j) (all : Whole P j) :
    Presents (B.scripts P (B.restrict sub j)) (B.restrict sub j) := by
  let : Stable (Scripts (P.Pres j)) :=
    DGCat.stable_full _ all.stable
  let : Stable (B.Bundle sub P j) :=
    DGCat.stable_full _ (B.stable_scripts _ dc)
  obtain ⟨c,r,e⟩ := all.cone
  obtain ⟨c',g⟩ := B.spill_cone sub P j c
  refine ⟨B.stable_scripts _ dc, B.scripts_stops _, c', ?_⟩
  rw [g]
  have := (B.spill_qff sub P j).full
  refine capture_roofs (P := P) ((stable_gapped B).comap
    (inputs (P.Pres j)).exact) c.apex.exact r e ?_
    ((B.spill sub P j).exact.comp c.apex.exact)
    (B.gapped_spill sub P j) ?_
  · intro W
    obtain ⟨w,hw⟩ := B.core_exists
    obtain ⟨_,f,hf,k⟩ := h c w (fun _ ne => hw.1 _ (ne <| sub ·)) W
    exact ⟨_,f,hf,w,hw,k⟩
  · rintro W ⟨w,hw,k⟩
    obtain ⟨p,_,hi,-⟩ := P.bounded (c.apex.h.obj W)
    obtain ⟨q,hq⟩ := can_pay θ w p
    exact ⟨p,_,hi,s c w hw p q hq W k⟩

lemma supplies (s : Sweeps B sub P j θ) (dc : P.DirectComplete)
    (h : Advances P j) (all : Whole P j)
    (p : ℝ) (X : D.Obj) (q : ℤ) (t : Col → ℚ) (hi : P.High p X)
    (ht : B.Core (-t)) (hq : -(q : ℝ)-1 < p - θ t) :
    B.Supplies P (B.restrict sub j) q X := by
  let : Stable (Scripts (P.Pres j)) :=
    DGCat.stable_full _ all.stable
  let : Stable (B.Bundle sub P j) :=
    DGCat.stable_full _ (B.stable_scripts _ dc)
  obtain ⟨c,-,e⟩ := all.cone
  obtain ⟨S,⟨k⟩⟩ := e.mem_essImage X
  obtain ⟨W,f,hf,x⟩ := h c (-t) (fun _ ne => ht.1 _ (ne <| sub ·)) S
  let k' := k.symm ≪≫ asIso (c.apex.h.map f)
  obtain ⟨Y,g,⟨i⟩⟩ :=
    (s c (-t) ht p q (by rwa [neg_neg]) W x).preimage c.apex.exact (P.high_iso hi k')
  exact B.supplies sub P j dc c q Y g (i ≪≫ k'.symm)

lemma goal (s : ∀ B, Sweeps B sub P j θ) (dc : P.DirectComplete)
    (h : Advances P j) (all : Whole P j) : FaceGoal sub P j θ :=
  ⟨fun B => box (@s B) dc h all, fun B => supplies (@s B) dc h all⟩

end Sweeps

/-- Full presentation for a board simultaneously; invokes the price seal
principle to bootstrap presenting from lifting cuts. -/
theorem whole [RoofLaw] {L : Type*} [Nonempty L] {P : L → Price D.triCat}
    (dc : ∀ i, (P i).DirectComplete)
    (common : ∀ i k, (P i).Pres j = (P k).Pres j)
    (z : Price.Sealed P j)
    (adv : ∀ i, Advances (P i) j)
    (sw : ∀ i, ∃ θ, Sweeps B sub (P i) j θ)
    (k : L) : Whole (P k) j := by
  have h (i : L) (S : Diag DG.seq (cpx (Raw H v)) → Prop) (e : S = (P i).Pres j)
      [Stable (Scripts S)] (c : ScriptCone S j) :
      (P i).LiftsCuts (C := (Scripts S).triCat) c.apex.h := by
    subst S
    obtain ⟨_,s⟩ := sw i
    exact Sweeps.lifts s (dc i) (adv i) c
  exact z.presents dc (common k) fun c i => h i _ (common k i) c

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

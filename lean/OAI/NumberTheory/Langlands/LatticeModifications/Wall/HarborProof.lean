module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockPath

/-!
# Background docks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Weather Staging Filter Shape Scene _root_.OAI.NumberTheory.Langlands.Witt

namespace Backdrop

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} (b : Backdrop S D T)
  {U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  {Γ : CFF.Frame F.K U A} {h : T ⊆ U} {u : (residual S F).MerTune (F.perf A)}

private lemma balanced_at (w : D.Places) (hu : b.Reading Γ h u) (i : S.Panel) :
    (u.tail i).Balanced := by
  obtain ⟨i,j⟩ := i
  have ha : At Γ h ((b.main i).tail j) (u.tail ⟨i,j⟩) := by
    obtain ⟨x,hx,rfl⟩ := MerTune.Reads.folio hu
    refine ⟨(x i).tail j, ?_,((x i).map_tail (Folio.script S _ i) j).symm⟩
    have e := congrArg (fun z => (z i).tail j) hx
    unfold Folio.score Score.map at e
    rwa [Tags.Framed.map_tail,Tags.Framed.map_tail] at e
  refine ha.balanced ?_
  suffices ((b.generic i).tail j).DetNoPole D by
    unfold generic Score.map at this
    rwa [Tags.Framed.map_tail] at this
  have hx : ((b.generic i).post j).DetNoPole D := b.balanced i j
  rw [Tags.Framed.post_eq_tail,Tags.rational_z] at hx
  simpa using hx.mul (Gauge.Sunny.diag (w := w) ((S.profile i).step j)).2.inv

end Backdrop

theorem harborProof [ReadingAPI] : HarborAPI where
  dock := by
    intro R S F D T b m hb w hw
    obtain ⟨c,hc,hbound⟩ := ReadingAPI.bound F b
    have e : ∀ᶠ V : Finset D.Places in boundaries w, ∀ᶠ d in atTop,
        ∀ i, Supplies F
          (Coset.mk _ (b.generic.close i)) (Backdrop.dockBound R m) V d := by
      simp only [eventually_all]
      intro i
      exact supplies_hop F ((hb i).hop.mono (by unfold Backdrop.dockBound; gcongr; omega)) w
    obtain ⟨V,k,hV,e⟩ := ((boundaries_subset hw).and ((boundaries_good w).and e)).exists
    obtain ⟨d,le,e⟩ := ((eventually_ge_atTop c).and e).exists
    refine ⟨V,k,hV,d,hc.trans_le le,?_⟩
    intro _ h _ _ _ _ _ _ _ Γ r hr short u hu
    have hs := hbound _ Γ hr (fun w hw => short w (k hw)) hu
    refine ⟨mul_nonneg (hc.le.trans le) hr,b.balanced_at w hu,
      fun i => (hs.tail i).mono (mul_le_mul_of_nonneg_right le hr),fun i => ?_⟩
    have ha : At Γ (k.trans h) (b.main.close i) (u.close i) := MerTune.Reads.close hu i
    obtain ⟨x,hx,ha⟩ := ha.widen (h := h) k
    exact e i h Γ hr short ha (by rw [hx]; rfl)

theorem harborAPI : HarborAPI :=
  letI := readingAPI
  harborProof

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

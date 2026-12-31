module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift

/-!
# Fog and bounded tickets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}
  [PointMarkerAPI R.p R.k R.n R.E]

lemma basic_ticket {i : R.I} {a}
    (b : BasicBound R.p R.k R.σ (S.profile i).word a)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p] (x : S.atlas ⊤ (CommAlgCat.of R.k K))
    {q} (m : point (S.fileSlot x i) q ∈ uAtlas.basic _ _ _ _ _) :
    ∃ g, ∃ h : S.Mark x i g,
      (marked.piece _ _ _ _ a).mem ((uBranch.result ..).app h.ticket) := by
  obtain ⟨d,e⟩ := (PointMarkerAPI.basic_iff ⟨le_top,le_top⟩ b _ _).mp m
  obtain ⟨g,h,t⟩ := S.exists_ticket x i d.val.1 e
  exact ⟨g,h, by rw [t,d.2]; exact d.val.2.2⟩

theorem clearSky [Subsingleton R.I] [BasicMarkAPI R.p R.k R.n R.E] : ClearSky R := by
  constructor
  intro S K _ _ _ _ x h B _ f i m
  cases subsingleton_or_nontrivial B with
  | inl s => exact s
  | inr _ =>
    inhabit PrimeSpectrum B
    have j := S.basic_of_markable _ _ m default
    unfold Shape.fileSlot at j
    rw [Hom.naturality, point_map] at j
    obtain ⟨_,b⟩ := BasicMarkAPI.bound (p := R.p) (k := R.k) R.σ (S.profile i).word
    obtain ⟨_,a,_⟩ := basic_ticket b x j
    exact (no_mist ⟨_,a⟩ h).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

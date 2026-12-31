module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Dots
public import OAI.NumberTheory.Langlands.AG.ProperMono
public import OAI.NumberTheory.Langlands.AG.RedCore
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Reflecting monicity from dots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
variable [ChartedAPI k]
variable {X Y Z : Space k}

lemma perf (h : PerfectQP X) : PerfectLocal p X := by
  have := h.qcSepScheme
  have := h.charted.isPerfect p
  infer_instance

include p in
lemma reduced_k : Reduced (Spec (baseAlg k)) :=
  (PerfectQP.of_iso (ptIso k).symm (.pt p)).charted.reduced

include p in
lemma dot_lift {f : X ⟶ Y} (h : Dotted X) (hy : Separated Y.toPt)
    (hf : Function.Surjective (ptMap f)) (y : Dot Y) : ∃ x, f.app x = y := by
  obtain ⟨S,hs,e,H⟩ := solid (𝟙 Y) hy (reduced_k p) y
  obtain ⟨t,ht⟩ := hf (spot y)
  have hn : (ptMap f ⁻¹' S).Nonempty :=
    ⟨t, show ptMap f t ∈ S from ht.symm ▸ H y (𝟙 _) (by simp) (Set.mem_range_self _)⟩
  obtain ⟨x,hx⟩ := h (hs.preimage (continuous_ptMap f)).isLocallyClosed hn
  exact ⟨x,e _ (by simpa [spot] using hx)⟩

lemma closed_pqp [PerfectLocal p X] (h : PerfectQP Y) {f : X ⟶ Y} (hf : ClosedImm f) :
    PerfectQP X := by
  let S := Set.range (ptMap f)
  have hs : IsClosed S := hf.pt.isClosed_range
  have hic := h.charted.red_closed hs
  obtain ⟨a,ha⟩ := hic.exists_lift (PerfectLocal.reduced p) f (range_red S).ge
  obtain ⟨b,hb⟩ := hf.exists_lift (reduced_red S) _ (range_red S).le
  have := hf.mono
  exact .of_iso ⟨a,b,by simp [← cancel_mono f,ha,hb],by simp [← cancel_mono (Y.red S).ι,ha,hb]⟩
    (h.red hs.isLocallyClosed)

lemma kernel_pqp [PerfectLocal p Y] (hx : PerfectQP X) (hy : Separated Y.toPt)
    (f : X ⟶ Y) : PerfectQP (pb f f) := by
  have := perf p hx
  exact closed_pqp p (hx.pb hx (PerfectQP.pt p).charted _ _) hy.compareBase

variable [IsAlgClosed k]

lemma kernel_desc [PerfectLocal p Y] (hx : PerfectQP X) (hy : Separated Y.toPt)
    (hz : Separated Z.toPt) {f : X ⟶ Y} {g : X ⟶ Z}
    (h : ∀ x y : Dot X, f.app x = f.app y → g.app x = g.app y) :
    pb.fst f f ≫ g = pb.snd f f ≫ g := by
  have q := kernel_pqp p hx hy f
  exact (dotted q).eq q.charted.reduced hz (fun x => h _ _ x.property)

lemma dot_iso [PerfectLocal p Y] (hx : PerfectQP X) (hu : UniversallyClosed X.toPt)
    (hy : Separated Y.toPt) (f : X ⟶ Y)
    (hm : Function.Injective (f.app : Dot X → Dot Y))
    (hf : Function.Surjective (ptMap f)) :
    IsIso f := by
  have := hx.qcSepScheme
  have := perf p hx
  have e : pb.fst f f = pb.snd f f :=
    kernel_desc p hx hy (QcSepScheme.sep X) (g := 𝟙 X) (fun _ _ h => hm h)
  have inj (A) : Function.Injective (f.app (A := A)) :=
    fun x y h => congrArg (fun g : pb f f ⟶ X => g.app (A := A) ⟨(x,y),h⟩) e
  have rep : Representable f :=
    (hy.graph (show X.toPt = f ≫ Y.toPt from rfl)).representable.comp
      ((representable X.toPt).pb_snd _)
  exact (PerfectLocal.closedImm_of_injective p rep (.of_comp hu hy) (fun _ _ _ _ _ => inj _))
    |>.isIso_of_reduced (PerfectLocal.reduced p) hf

/-- The target membership in a proper quotient holds after coequalizing fibers. -/
def Glue (f : X ⟶ Y) : Prop :=
  ∀ (Z : Space k) (j : X ⟶ Z), PerfectQP Z → UniversallyClosed j →
    Function.Surjective (ptMap j) →
    pb.fst j j ≫ f = pb.snd j j ≫ f →
    ∃ g, j ≫ g = f

include p in
private lemma factor_surj [PerfectLocal p Y]
    (hx : PerfectQP X) (ux : UniversallyClosed X.toPt)
    (hy : Separated Y.toPt) (hz : PerfectQP Z) (uz : UniversallyClosed Z.toPt)
    {f : X ⟶ Y} {j : X ⟶ Z} (glue : Glue f)
    (onto : Function.Surjective (ptMap f)) (surj : Function.Surjective (ptMap j))
    (h : ∀ x y : Dot X, j.app x = j.app y ↔ f.app x = f.app y) :
    ∃ g, ClosedImm g ∧ f ≫ g = j := by
  have := perf p hz
  have := hz.qcSepScheme
  have hs := QcSepScheme.sep Z
  obtain ⟨g,rfl⟩ := glue Z j hz (.of_comp ux hs) surj
    (kernel_desc p hx hs hy (fun x y => (h x y).mp))
  have iso : IsIso g := by
    apply dot_iso p hz uz hy
    · intro x y e
      obtain ⟨a,rfl⟩ := dot_lift p (dotted hx) hs surj x
      obtain ⟨b,rfl⟩ := dot_lift p (dotted hx) hs surj y
      exact (h a b).mpr e
    · rw [ptMap_comp'] at onto
      exact onto.of_comp
  exact ⟨inv g,.of_isIso _,by simp⟩

theorem factor [PerfectLocal p Y]
    (hx : PerfectQP X) (ux : UniversallyClosed X.toPt)
    (hy : Separated Y.toPt) (hz : PerfectQP Z) (uz : UniversallyClosed Z.toPt)
    {f : X ⟶ Y} {j : X ⟶ Z} (glue : Glue f) (onto : Function.Surjective (ptMap f))
    (h : ∀ x y : Dot X, j.app x = j.app y ↔ f.app x = f.app y) :
    ∃ g, ClosedImm g ∧ f ≫ g = j := by
  have := hz.qcSepScheme
  have uj : UniversallyClosed j := .of_comp ux (QcSepScheme.sep _)
  let S := Set.range (ptMap j)
  let i := (Z.red S).ι
  have c : IsClosed S := uj.isClosedMap.isClosed_range
  have ci : ClosedImm i := hz.charted.red_closed c
  obtain ⟨r,er⟩ := ci.exists_lift hx.charted.reduced j (range_red S).ge
  have surj : Function.Surjective (ptMap r) := by
    intro t
    obtain ⟨a,e⟩ := (range_red S).le (Set.mem_range_self t)
    exact ⟨a,ci.pt.injective (by rw [← ptMap_comp,er]; exact e)⟩
  have h' (x y : Dot X) : r.app x = r.app y ↔ f.app x = f.app y := by
    rw [← h, ← er]
    exact ((mono_iff_injective i).mp ci.mono _).eq_iff.symm
  obtain ⟨g,cg,eg⟩ := factor_surj p hx ux hy (hz.red c.isLocallyClosed)
    (ci.universallyClosed.comp uz) glue onto surj h'
  exact ⟨g ≫ i,cg.comp ci,by rw [← Category.assoc,eg,er]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe

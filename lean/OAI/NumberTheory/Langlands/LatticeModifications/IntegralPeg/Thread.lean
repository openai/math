module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Scatter
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.SingleTop
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-! Generation at any level with an admissible marker -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {l : ℕ}
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [SingleTop p k n E]

private lemma match_down (d : ∀ s ∈ w, s.rank = 1)
    {C : Space k} {i : C ⟶ chain p k w} {x}
    (s : IsPullback i C.toPt (chain.src ..) x)
    {β γ : Op C.toPt} (bd : β.HasDegree 0) (gd : γ.HasDegree 0)
    (m : sumOut β = sumOut γ) :
    β = γ := by
  let t := (chain.orient p k w).base s
  have h : t.Strong _ := (chain.orient_strong ..).base s
  obtain ⟨a,rfl,f⟩ := h.exists_divide (.id _) (Category.id_comp _) β
  obtain ⟨b,rfl,g⟩ := h.exists_divide (.id _) (Category.id_comp _) γ
  have fa := f _ bd
  have gb := g _ gd
  simp only [zero_sub,neg_neg] at fa gb
  suffices a = b by rw [this]
  refine sub_eq_zero.mp (SingleTop.detect d s
    (Op.mem_graded.mp (Submodule.sub_mem _ (Op.mem_graded.mpr fa) (Op.mem_graded.mpr gb))) ?_)
  rw [map_sub, sub_eq_zero]; exact m


variable [Finite E] [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [DropHomotopy p k n E] [Cupola k p n E]
  [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
  [MarkerProper p k n E] [MarkerIntegralAPI p k n E] [J.Valid p k n σ]
  [IsAlgClosed k] [OpDetectAPI k] [Good (pt k)] [CycleAPI k]
  [ChowPointAPI k] [GradeLaw (Space k)]

lemma peg_span_here (d : ∀ s ∈ w, s.rank = 1)
    {a t : ℕ} (r : MarkRange w a t l) {x : pt k ⟶ marked p k σ w}
    (hx : marked.MapsBounded x a)
    {Y : Space k} (py : BProper Y.toPt) :
    Shelf p σ w l Y := by
  have hl : 0 < l := Nat.cast_pos.mp (r.pos.trans_le r.le)
  let F := latSpace.F p k n 1 σ
  let c := pb.snd (chain.src p k w) F
  let b := bare (k := k) p σ w l
  let z := latSpace.stdHom p k n E
  obtain ⟨C,i,_,s⟩ := obtain_pb c z
  obtain ⟨X,j,e,q⟩ := obtain_pb (returnLeg.drop w l F (𝟙 _)) i
  change IsPullback i C.toPt c z at s
  let φ := dropOrient (k := k) p σ w l
  have v : Vent z c b φ := uBranch.vent
  have sq := Vent.top_square s q v.over
  have pc := v.proper.base s
  have h : (φ.base q).Homotopy (-jetDim n E l : ℤ) :=
    ⟨(returnLeg.strong_orientDrop ..).base q, v.fiber s q⟩
  have o := returnLeg.strong_orient w l F (𝟙 _)
  have inj := Cupola.detect hl py sq
  have recipe {a t : ℕ} (r : MarkRange w a t l) {x : pt k ⟶ marked p k σ w}
      (hx : marked.MapsBounded x a) :
      ∃ β : Op C.toPt, β.HasDegree 0 ∧ sumOut β = Op.unit _ ∧
        β.thenAs (φ.base q) rfl = (bead t l x).base sq := by
    obtain ⟨β,D,E⟩ := unpack pc h ((bead_degree r hx).base sq)
    exact ⟨β,D,(v.mass_eq s q E).symm.trans (bead_mass r hx),E⟩
  obtain ⟨β,D,m,g⟩ := recipe r hx
  have sq' := s.paste_horiz (pb.isPullback ..)
  constructor
  · intro α hd
    refine scatter o sq py inj pc h (μ := bead t l x) ?_ _ ?_ α hd
    · intro y
      rwa [match_down d sq' (dot_degree y) D ((dot_mass pc y).trans m.symm)]
    · intro y
      exact Submodule.subset_span ⟨a,t,x,y,r,hx,rfl⟩
  · obtain ⟨f,H⟩ := counter o sq py inj (bead t l x)
    refine ⟨f,?_⟩
    intro a' t' x' r' hx'
    apply H
    obtain ⟨β',D',m',g'⟩ := recipe r' hx'
    rw [← g, ← g', match_down d sq' D D' (m.trans m'.symm)]

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg

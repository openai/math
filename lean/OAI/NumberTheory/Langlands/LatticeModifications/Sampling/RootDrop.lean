module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AccessCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tiler
public import OAI.NumberTheory.Langlands.HassePure
import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongWeak
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.AG.Immersion

/-! # From any marked exposure to a marked exposure after all cuts

'Marked exposure' means at a field point of the given selection
(or cut). Preserve the label through proper background movement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
    {s : Y.gd.Pixel} {d : ℕ} {H : Hasse s d}
    {D : Setting R} {r : Reading D O}

lemma Hasse.reachable [ChartDimAPI R.k] (h : H.Proper (S.overhead O.level))
    (hy : Charted Y.space)
    (pure : ∀ x : s.space.Pt, IsMin x → HasDim x (S.overhead O.level + d))
    (w : H.Welcoming) : H.Accessible ∧ H.FinalPure := by
  constructor
  · intro i hi x hx he
    obtain ⟨t,ht,c,around⟩ := w i (by omega) x hx he
    let u := H.step i
    obtain ⟨y,e⟩ : point x.pt ⊥ ∈ Set.range (ptMap u.inc) := by rw [u.range]; exact hx
    have := (u.space_charted hy).quasiSober
    obtain ⟨z,m,l⟩ := pt_exists_isMin y
    have sp : ptMap u.inc z ⤳ point x.pt ⊥ :=
      e ▸ Specializes.map l (continuous_ptMap _)
    refine ⟨t,ht,c,_,around _ (u.mem z) sp,sp.mem_closure,?_⟩
    rw [HasDim,dimCl_of_closedEmbedding (u.closed_inc hy).pt]
    exact h.pure hy pure ⟨i,by omega⟩ z m
  · intro i hi x m
    rw [show S.overhead O.level + 1 = S.overhead O.level + d - i.val by omega]
    exact h.pure hy pure i.castSucc x m

section
open CFF
variable {k : Type} [Field k] [IsAlgClosed k] {K : FunctionField k}
    {X : Space k} {G : GD X}

/-- A section of positive song degree, not constantly zero, has a zero. -/
lemma song_drop (x : Song K G) (L : ELine G) (s : L.sheaf.val.Sec)
    (hs : L.sheaf.InvariantSec s) (hn : point x.gen ⊥ ∈ s.nonvanishing)
    (pos : 0 < x.degreeR (EPicR.cls L)) :
    ∃ w, point (x.loc w) (primeMap (K.locRes w) ⊥) ∈ s.zeroSet := by
  by_contra! miss
  rw [x.degreeR_cls,x.deg_cls L (x.section_ne_zero L s hn), Rat.cast_pos] at pos
  have zero w : x.order L w (s.eval x.gen) = 0 := by
    obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
    have ok : point (x.loc w) (primeMap (K.locRes w) ⊥) ∈ s.nonvanishing :=
      not_not.mp (fun h => miss w (s.zeroSet_eq.symm ▸ h))
    have ne := (s.point_mem_nonvanishing_frame e _).mp ok
    rw [x.order_section L s hs w e]
    exact ((K.residue_ne w _).mp ne).2
  simp [zero] at pos
end

lemma center_drop (h : H.Proper (S.overhead O.level))
    {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y K T}
    {i : Fin (d+1)}
    (front : point b.gen.pt ⊥ ∈ (H.step i).set)
    (edge : point b.gen.pt ⊥ ∉ (H.step (i.val+1)).set)
    (pos : 0 < price H.line b) :
    ∃ w, point (b.center w).pt ⊥ ∈ (H.step (i.val+1)).set := by
  let x := b.song.pixel _ front
  have ok : point x.gen ⊥ ∉ (H.sec i).zeroSet := by
    rw [← h.zero]
    exact edge
  rw [(H.sec i).zeroSet_eq, Set.notMem_compl_iff] at ok
  let L := H.L.pull (GD.Pixel.down (H.sub i))
  have eq : price H.line b = H.q * x.degreeR (EPicR.cls L) := by
    have outer := GD.Pixel.le_iff.mp (H.sub i) front
    rw [price_eq _ _ outer,Hasse.line,map_smul]
    unfold L
    rw [← EPicR.pull_cls,x.degreeR_pull]
    rfl
  rw [eq] at pos
  obtain ⟨w,hw⟩ := song_drop x L _ (H.invariant i) ok (pos_of_mul_pos_right pos h.pos.le)
  rw [← h.zero,Set.mem_preimage,ptMap_point] at hw
  refine ⟨w, ?_⟩
  change point (Y.space.map (K.locRes w) _) _ ∈ _
  rw [point_map]
  exact hw

variable [NeZero O.level] [ChartDimAPI R.k] [AccessAPI R]

/-- Every label appearing in a marked event in the selection appears also
in a marked event of the final step. -/
theorem root_drop (h : H.Proper (S.overhead O.level)) (w : H.Welcoming)
    (v : O.Valid) (hy : Charted Y.space) (proper : PQPProper (s.inc ≫ Y.map))
    (pure : ∀ x : s.space.Pt, IsMin x → HasDim x (S.overhead O.level + d))
    (rings : Rings r H.line)
    {x : RootPt Y (baseAlg R.k)} (hx : point x.pt ⊥ ∈ s.set)
    {a : D.Stone} (e : a ∈ x.event r) :
    ∃ y : RootPt Y (baseAlg R.k), point y.pt ⊥ ∈ (H.step d).set ∧ a ∈ y.event r := by
  obtain ⟨acc,final⟩ := Hasse.reachable h hy pure w
  suffices ∀ i ≤ d, ∃ y : RootPt Y (baseAlg R.k),
      point y.pt ⊥ ∈ (H.step i).set ∧ a ∈ y.event r from this _ le_rfl
  intro i hi
  induction i with
  | zero => rw [h.start]; exact ⟨x,hx,e⟩
  | succ i ih =>
    obtain ⟨z,hz,f⟩ := ih (by omega)
    by_cases ok : point z.pt ⊥ ∈ (H.step (i+1)).set
    · exact ⟨z,ok,f⟩
    obtain ⟨U,g,p,surj⟩ := hy.atlas
    have rep := PQPRep.of_immersion hy hy (Immersion.of_isIso (𝟙 _))
    have vc : VClosed (baseAlg R.k) := show VClosed R.k from .of_frac R.k
    have m : z.map (fromBase _) = z := by
      change z.map (𝟙 _) = _
      exact RootPt.ext (z.badge.map_id) (Y.space.map_id _)
    let j : Fin d := ⟨i,hi⟩
    obtain ⟨t⟩ := Hasse.tour (i:=j) v hy h hz ok (.inr ⟨z,m.symm⟩) acc final proper vc f
      rep (fun _ : Unit => g) (fun _ _ => ⟨(),p,surj _⟩)
    have pos := rings t.b (GD.Pixel.le_iff.mp (H.sub j) t.within) ⟨a,t.event⟩ t.moving
    obtain ⟨w,drop⟩ := center_drop h (i:=j.castSucc) t.within t.edge pos
    exact ⟨t.b.center w,drop,
      (t.b.sat w).event_subset_map r _ (t.b.event_sat _ _ t.event)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

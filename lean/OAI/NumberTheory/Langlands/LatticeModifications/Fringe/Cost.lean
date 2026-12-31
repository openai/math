module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Wage
import OAI.NumberTheory.Langlands.AG.EQC.Preadditive
import OAI.NumberTheory.Langlands.AG.QC.PShortSeq.ShortSeq
import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-!
# One-layer determinant
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory GhostSystem.Lat
open scoped TensorProduct

section
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

lemma empty_epic [IsEmpty X.Pt] (a b : EPic G) : a = b := by
  have ext {M N : EQC G} (f g : M ⟶ N) : f = g := by
    refine EQC.hom_ext (QC.hom_ext fun A x v => ?_)
    cases subsingleton_or_nontrivial A
    · exact (Module.subsingleton A _).elim _ _
    · exact isEmptyElim (Space.point x (Classical.ofNonempty))
  exact Quotient.inductionOn₂ a b (fun _ _ => ELine.cls_eq ⟨0,0,ext _ _,ext _ _⟩)

private lemma det_unique {P : EQC G} {r t} (h : P.val.HasRank r) (h' : P.val.HasRank t) :
    (P.det h).cls = (P.det h').cls := by
  cases isEmpty_or_nonempty X.Pt
  · exact empty_epic _ _
  · obtain ⟨⟨A,x,p⟩,_⟩ := Quot.exists_rep (Classical.ofNonempty : X.Pt)
    obtain rfl := ((h x).rank p).symm.trans ((h' x).rank p)
    rfl
end

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  [PerfectLocal p X] [PerfectLocal p G.arr]
  [PerfectLocal p Y] [PerfectLocal p H.arr]
  {L M N : s.Lat} {f : Y ⟶ X}

private def Faith (h : N ≤ L) : Prop :=
  ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
    L.proj N h x v = 0 → v.val ∈ (N.atPt x).sub

private lemma subfaith (h : M ≤ L) (i : N ≤ M) (k : Faith (i.trans h)) : Faith i := by
  intro A _ x v hv
  apply k x ⟨v.val,h x v.property⟩
  rw [← cmp_proj i (i.trans h) h le_rfl x v, hv]
  exact map_zero ((GhostSystem.Lat.cmp i _ h le_rfl).hom.appL x)

-- As in Lat.RedPair.pshort, only requiring faithfulness for the long pair.
private lemma chain_short (h : L.Down 1 M) (i : N ≤ M) (j : N ≤ L) (k : Faith j) :
    QC.PShortSeq (cmp i j h.le le_rfl).hom (cmp j h.le le_rfl i).hom := by
  refine .of_perfect p h.hasRank.isBundle ?_
  intro A _ x
  constructor
  · refine (injective_iff_map_eq_zero ((GhostSystem.Lat.cmp ..).hom.appL x)).mpr (fun z => ?_)
    obtain ⟨v,rfl⟩ := M.surj_proj _ _ x z
    rw [QC.Hom.appL_apply, cmp_proj]
    exact fun hz => M.proj_zero _ _ _ (k x _ hz)
  · intro y
    constructor
    · obtain ⟨v,rfl⟩ := L.surj_proj _ _ x y
      rw [cmp_proj,h.proj_eq_zero]
      exact fun hv => ⟨M.proj _ _ x ⟨v.val,hv⟩,cmp_proj ..⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨v,rfl⟩ := M.surj_proj _ _ x z
      rw [cmp_proj,cmp_proj,h.proj_eq_zero]; exact v.property
  · intro z
    obtain ⟨v,rfl⟩ := L.surj_proj _ _ x z
    exact ⟨L.proj _ _ x v,cmp_proj ..⟩
private def exactCost (L M : s.Lat) (a : EPic G) : Prop :=
  ∀ i : M ≤ L, Faith i → ∃ (r : ℕ) (h : (L.quot M i).val.HasRank r),
    a = ((L.quot M i).det h).cls

lemma Wage.cost {a : EPic G} (w : Wage L M a) {r} (h : L.Down r M) :
    a = fee h := by
  have cost : exactCost L M a := by
    refine Wage.induction ?_ ?_ w
    · intro L _ _
      have t : L.Down 0 L := fun _ _ _ => Lat.down_zero.mpr rfl
      exact ⟨_,t.hasRank,by rw [EQC.det_zero]⟩
    · intro L M N a h w ih j k
      have i := w.le
      obtain ⟨r,rk,ea⟩ := ih i (subfaith h.le i k)
      have hs := chain_short h i j k
      have e : QC.RankedSES r 1
          (cmp i j h.le le_rfl).hom (cmp j h.le le_rfl i).hom :=
        fun _ x => ⟨rk x,h.hasRank x,(hs x).exact,(hs x).inj,(hs x).surj⟩
      exact ⟨_,e.middle, by
        rw [ea,EQC.det_exact _ _ e,add_comm]⟩
  obtain ⟨_,t,rfl⟩ := cost h.le (fun x v => (h.proj_eq_zero x v).mp)
  exact det_unique t h.hasRank

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe

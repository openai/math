module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Haul
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.FundamentalCurve.CornerBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Trim via strict projection onto nearby rational cuts, and a clear test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

variable {X Y : B.R.NG}
variable (L : T.Level)

/-- Transverse clear path with output wire of prescribed size. -/
def Spar : Prop :=
  ∀ {X : B.R.NG} (f : Mor X X) (Y : B.R.NG), L.wires.size Y = L.wires.score.rank f →
    ∃ (S : B.R.NG) (i : Mor (X ⊗ₒ S) (Y ⊗ₒ S)), 0 < L.wires.size S ∧
      L.wires.score.Clear i ∧
      L.wires.score.rank ((f ▷ₐ S) ≫ₐ i) = L.wires.score.rank f * L.wires.size S

theorem snowSize_wire (X : B.R.NG) : L.wires.size X = (B.R.ofNG X).rank :=
  B.R.rkNG_aid X

theorem mass_size (X : B.R.NG) : B.R.wires.mass X = L.wires.size X := by
  rw [snowSize_wire, Bundle.rank,B.R.rank_eq_len]
  exact Sb.rk_top _

private theorem close_idem {C : Ac} [Abel C] [Measured C] {X : C}
    (f g : Mor X X) (h : g ≫ₐ g = g) :
    (len C).rk (f ≫ₐ (aid X - g)) ≤ dist f.range g.range := by
  have eq := (aid X - g).dist_push_le f.range g.range

  rw [← Mor.range_seq,← Mor.range_seq, Mor.seq_sub g,Mor.seq_aid,h,sub_self,
    Mor.range_zero] at eq
  have b (p : Sb X) : dist p ⊥ = (len C).sb p := by
    show gap p ⊥ + gap ⊥ p = _
    simp [gap,Sb.rk_eq]
  rwa [b] at eq

/-- Range in the ambient wire lattice. -/
def icePanel (f : Mor X Y) : B.R.wires.pred Y := (B.R.ng.map f).range

set_option backward.isDefEq.respectTransparency.types false in
theorem icePanel_rk (f : Mor X Y) : rk (icePanel f) = L.wires.score.rank f := rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem icePanel_close {f g : Mor X X} (h : g ≫ₐ g = g) :
    L.wires.score.rank (f ≫ₐ (aid X - g)) ≤ dist (icePanel f) (icePanel g) :=
  close_idem (B.R.ng.map f) (B.R.ng.map g) h

omit [SecondCountableTopology T.K] in
theorem icePanel_cyl (f : Mor X Y) (S : B.R.NG) :
    icePanel (f ▷ₐ S) = B.R.wires.ten.cyl S (icePanel f) := by
  show ((B.R.ng.map f) ▷ₐ (B.R.ng S)).range = _
  erw [Mor.range_tensor,Mor.range_aid,Sb.tensor_top,B.R.wires_cyl]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem icePanel_seq_le (f : Mor X Y) {Z} (g : Mor Y Z) : icePanel (f ≫ₐ g) ≤ icePanel g := by
  unfold icePanel
  erw [AF.map_seq,Mor.range_seq]
  exact ((B.R.ng.map g).push_mono le_top).trans (Mor.push_top _).le

set_option backward.isDefEq.respectTransparency.types false in
private theorem icePanel_corner (c : Corner X Y) : icePanel c.e = icePanel c.i :=
  le_antisymm (icePanel_seq_le ..) (c.i_e ▸ icePanel_seq_le c.i c.e)

omit [SecondCountableTopology T.K] in
theorem icePanel_horizontal [ResolutionAPI false] {f : Mor X Y} (hf : f ∈ range L.liftArrow) :
    L.D.sub.mem (icePanel f) := by
  obtain ⟨_,rfl⟩ := hf
  exact (L.mem_range_liftCut_iff _).mp ⟨_,L.liftCut_range _⟩

variable [L.CoreScores] [L.wires.Interchange]

set_option backward.isDefEq.respectTransparency.types false in
private theorem wire_ice (comp : L.Compress)
    {p : B.R.wires.pred X} (hp : L.WireCut (X:=X) p) :
    ∃ (S : B.R.NG) (g : Mor (X ⊗ₒ S) (X ⊗ₒ S)),
      L.wires.size S = 1 ∧ L.wires.score.Strict g ∧ g ≫ₐ g = g ∧
      icePanel g = B.R.wires.ten.cyl S p := by
  have pl : rk p ≤ L.wires.size X := by
    rw [← L.mass_size]
    exact rk_mono le_top
  obtain ⟨Y,y⟩ := L.wires.exists_size (r:=rk p) ((len _).sb_nonneg (X:=B.R.ng X) p)
  obtain ⟨Z,z⟩ := L.wires.exists_size (sub_nonneg.mpr pl)
  have hy : B.R.rank (Sb.obj p) = (B.R.ofNG Y).rank := by
    rw [← L.snowSize_wire,y,B.R.rank_eq_len]
    rfl

  have hz : (B.R.ofNG X).rank = (B.R.ofNG Y).rank + (B.R.ofNG Z).rank := by
    rw [← L.snowSize_wire, ← L.snowSize_wire, ← L.snowSize_wire,y,z,add_sub_cancel]
  obtain ⟨S,s,h⟩ := comp.split (fun _ : Unit => X) (fun _ => Y) (fun _ => Z)
    (fun _ => p) (fun _ => hp) (fun _ => hy) (fun _ => hz)
  obtain ⟨c,_,hc⟩ := h ()
  have strict {U V : B.R.NG} {g : Mor U V} (k : L.WireStrict g) :
      L.wires.score.Strict g := by
    obtain ⟨_,h,rfl⟩ := k
    exact (L.strict_liftArrow _).mpr h
  refine ⟨_,c.e,(L.snowSize_wire _).trans s,(strict hc.valid.p).seq (strict hc.valid.i),c.e_e,?_⟩
  rw [icePanel_corner,icePanel]
  erw [hc.range_eq,Sb.tensor_top,B.R.wires_cyl]
  rfl

-- "Exists word of object" wouldn't be convenient because of casts.
-- Use a singleton slot constructor.
omit [L.wires.Interchange] [L.CoreScores] in
private theorem slot {S : B.R.NG} (h : 0 < L.wires.size S) {x w : Finset B.pool.I}
    (d : Disjoint x w) :
    ∃ i, ∃ hi : B.pool.wire i = ⟨S,h⟩,
      Disjoint x (B.pool.single _ i hi).rows ∧ Disjoint (x ∪ (B.pool.single _ i hi).rows) w := by
  obtain ⟨i,hi,fr⟩ := B.pool.fresh_finset (x ∪ w) ⟨S,h⟩
  exact ⟨i,hi, by simpa [d] using fr⟩

set_option backward.isDefEq.respectTransparency.types false in
omit [L.wires.Interchange] in
private theorem pooled_gap (u : B.pool.Word) {f g : Mor u.baseObj u.baseObj}
    (h : g ≫ₐ g = g) (ε)
    (e : dist (icePanel f) (icePanel g) < ε * L.wires.size u.baseObj) :
    L.score.rank ((1 - B.put u g) * B.put u f) < ε := by
  rw [← L.put_aid u,← L.put_sub,← L.put_seq,(L.put_pres u).rank,
    ← div_eq_mul_inv,div_lt_iff₀ (inv_pos.mp (L.put_pres u).pos)]
  exact (L.icePanel_close h).trans_lt e

set_option backward.isDefEq.respectTransparency.types false in
private theorem get_hook [ResolutionAPI false]
    (dense : L.D.sub.CodesDense) (comp : L.Compress)
    (u : B.pool.Word) {f : Mor u.baseObj u.baseObj}
    (hf : f ∈ range L.liftArrow) (idem : IsIdempotentElem (B.put u f))
    {ε} (pos : 0 < ε) {w} (dis : Disjoint u.rows w) :

    ∃ x i, u.rows ⊆ x ∧ Disjoint x w ∧ i ∈ B.model.onWord x ∧ L.score.Strict i ∧
      L.score.rank ((1-i)*B.put u f) < ε ∧ L.score.rank ((1-B.put u f)*i) < ε := by
  obtain ⟨p,hp,dist⟩ := Metric.mem_closure_iff.mp (dense u.baseObj
    ⟨_, L.icePanel_horizontal hf⟩) _ (mul_pos pos (inv_pos.mp (L.put_pres u).pos))
  obtain ⟨S,g,s,hg,e,r⟩ := L.wire_ice comp (p:=L.D.sub.incl p)
    ⟨Bundle.d_ne_bot.mp hp,L.D.sub.incl_mem _⟩
  obtain ⟨i,hi,du,d⟩ := L.slot (s.symm ▸ one_pos) dis
  let v := B.pool.single _ i hi
  let z := u.pair v du
  let f' : Mor z.baseObj z.baseObj := f ▷ₐ S
  have close : Dist.dist (icePanel f') (icePanel g) < ε * L.wires.size z.baseObj := by
    change Dist.dist (icePanel (f ▷ₐ S)) _ < ε * L.wires.size (u.baseObj ⊗ₒ S)
    rw [icePanel_cyl,r,B.R.wires.dist_cyl,L.mass_size,L.wires.size_tensor,s,mul_one,mul_one]
    exact dist
  have ef : B.put z f' = B.put u f := L.put_pad u v du f

  have eid : f' ≫ₐ f' = f' := L.put_inj z (by rw [L.put_seq,ef]; exact idem)
  refine ⟨z.rows,B.put z g,by simp [z],by simpa [z,v] using d,L.put_on ..,
    (L.put_pres z).strict hg,?_,?_⟩
  · rw [← ef]
    exact L.pooled_gap z e _ close
  · rw [← ef]
    exact L.pooled_gap z eid _ ((dist_comm ..).trans_lt close)

private theorem get_line (sp : L.Spar)
    {x w} (dis : Disjoint x w) {a} (ha : a ∈ B.model.onWord x) :
    ∃ v t, x ⊆ v ∧ Disjoint v w ∧ t ∈ B.model.onWord v ∧ L.score.rat t ∧
      L.score.rank t ≤ L.score.rank a ∧ L.score.rank (t*a) = L.score.rank a := by
  obtain ⟨u,rfl⟩ := B.pool.exists_word x
  obtain ⟨f,rfl⟩ := L.put_of u ha
  obtain ⟨Y,y⟩ := L.wires.exists_size (L.wires.score.rank_nonneg f)
  obtain ⟨S,i,ps,ci,e⟩ := sp f Y y
  obtain ⟨a,ha,d1,dw⟩ := L.slot ps dis
  let v := B.pool.single _ a ha
  let u' := u.pair v d1
  let f' : Mor u'.baseObj u'.baseObj := f ▷ₐ S
  have y' : L.wires.size (Y ⊗ₒ S) = L.wires.score.rank f' := by
    simpa [f',L.wires.size_tensor,y] using ((L.wires.whisker S ps).rank f).symm
  have e' : L.wires.score.rank (f' ≫ₐ i) = L.wires.score.rank f' :=
    e.trans ((L.wires.whisker S ps).rank f).symm
  obtain ⟨Z,j,p,pz,cj,_,jp⟩ := L.wires.compare_size
    (y'.trans_le (L.wires.rank_le_src f'))
  obtain ⟨b,hb,d2,dw2⟩ := L.slot pz (show Disjoint u'.rows w from by simpa [u',v] using dw)
  let v' := B.pool.single _ b hb
  let z := u'.pair v' d2

  let g : Mor z.baseObj z.baseObj := f' ▷ₐ Z
  let k : Mor z.baseObj z.baseObj := (i ▷ₐ Z) ≫ₐ j
  have ck : L.wires.score.Clear k := ((L.wires.whisker Z pz).clear ci).seq cj
  have short : L.wires.score.rank k ≤ L.wires.score.rank g :=
    calc
      _ ≤ _ := L.wires.seq.rank_right _ _
      _ ≤ _ := L.wires.rank_le_src j
      _ = _ := by
        rw [L.wires.size_tensor, y']
        exact ((L.wires.whisker Z pz).rank f').symm
  have eq : L.wires.score.rank (g ≫ₐ k) = L.wires.score.rank g := by
    refine le_antisymm (L.wires.seq.rank_left ..) ?_
    calc
      _ = _ := (L.wires.whisker Z pz).rank f'
      _ = L.wires.score.rank ((f' ≫ₐ i) ▷ₐ Z) := by rw [(L.wires.whisker Z pz).rank,e']
      _ = L.wires.score.rank ((g ≫ₐ k) ≫ₐ p) := by
        erw [wr_seq, Mor.seq_assoc g]; simp [k,jp,g]
      _ ≤ _ := L.wires.seq.rank_left ..
  rw [← show B.put z g = _ from (L.put_pad u' v' d2 f').trans (L.put_pad u v d1 f)]
  refine ⟨z.rows,B.put z k,?_, by simpa [z,v'] using dw2,L.put_on ..,
    (L.put_pres z).rat ck.rat,?_,?_⟩
  · simp only [z,u',Pool.Word.rows_pair]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · rw [(L.put_pres z).rank,(L.put_pres z).rank]
    exact mul_le_mul_of_nonneg_right short (L.put_pres z).pos.le
  · rw [← L.put_seq,(L.put_pres z).rank,(L.put_pres z).rank,eq]

theorem haul [ResolutionAPI false] [L.score.Sylvester] (sp : L.Spar)
    (comp : L.Compress) (dense : L.D.sub.CodesDense) :
    L.Haul := by
  intro u f hf idem ε pos w dis
  obtain ⟨x,i,ux,dx,mi,hi,l,r⟩ := L.get_hook dense comp u hf idem pos dis
  let a := (1-B.put u f)*i
  have ma : a ∈ B.model.onWord x :=
    mul_mem (sub_mem (one_mem _) (B.model.mono ux (L.put_on ..))) mi
  obtain ⟨v,t,xv,dv,mt,ht,lt,eq⟩ := L.get_line sp dx ma
  refine ⟨v,i,t,ux.trans xv,dv,B.model.mono xv mi,mt,hi,ht,l,r,lt.trans_lt r,?_⟩
  intro z i0 t0 f0
  have h : a*z = z := by
    rw [sub_mul,one_mul,sub_eq_zero] at i0
    unfold a
    rw [mul_assoc,← i0,sub_mul,one_mul,f0,sub_zero]
  have k := L.score.sylvester t a z
  rw [eq,mul_assoc t,h,t0,L.score.rank_zero] at k
  exact L.score.rank_eq_zero.mp (le_antisymm (le_of_add_le_add_left k)
    (L.score.rank_nonneg _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

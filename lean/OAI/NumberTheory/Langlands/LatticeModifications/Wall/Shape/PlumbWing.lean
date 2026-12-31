module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Plumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.PlumbChart
import OAI.NumberTheory.Langlands.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG Space

variable {R : Roster} [ChartDimAPI R.k] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k] [ChowModelAPI R.k] [FlatBasic R.k] [CycleAPI R.k]
  [Ground.Basis R.toGround] [LocalDegreeAPI R.k] [ChowPointAPI R.k]
  [ECyAPI R.k] [AffPosAPI R.k]
  {S : Shape R} [S.WhirAPI]
  {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}

public lemma Whir.wing_pos (w : S.Whir f) (hd : DimLE X (S.overhead l))
    {z : ECy X (S.overhead l)} (hz : z.Effective) (x) :
    0 ≤ S.wingNumber f z x ∧
      (0 < S.wingNumber f z x ↔
        ∃ p, HasDim p (S.overhead l) ∧ ratPt x ∈ closure {p} ∧ ECy.coeff p z ≠ 0) := by
  obtain ⟨U,u,hu,s⟩ := w.charted.atlas
  obtain ⟨y,rfl⟩ := hu.charted.exists_ratPt_lift w.charted (s (ratPt x))
  have hi := (w.chart hu).iso y
  rw [comp_app] at hi
  have := hu.good
  rw [(S.whirLaw l).chart w hu z y,R.degree_flat _ hi]
  rw [← ptMap_ratPt,← spot_bpt]
  refine Fid.positive_test w.charted hd hu ?_ (hi.comp (Ground.isolated_flat ..)) hz
  rw [S.overhead_eq,Nat.card_eq_fintype_card]

public lemma Stand.wing_one [S.BedAPI] (h : S.Stand f)
    (hir : IrreducibleSpace X.Pt) (x) :
    ∃ c : ECy X (S.overhead l),
      S.wingNumber f c x = 1 ∧
      ∀ z, z = S.wingNumber f z x • c ∧
        (z.Effective ↔ 0 ≤ S.wingNumber f z x) := by
  have w := h.whir
  have := h.charted.quasiSober
  have := h.charted.t0
  have one (y : X.Pt) (hy : HasDim y (S.overhead l)) : genericPoint X.Pt = y :=
    ((genericPoint_specializes y).antisymm
      (Cup.top_min h.dim hy (genericPoint_specializes y))).eq
  obtain ⟨_,_,a⟩ := h.cart
  obtain ⟨p,ht⟩ := ((S.bed _).lift h.charted a).top h.dim inferInstance
  obtain ⟨z,hz⟩ := ECy.exists_coeff h.charted h.dim (fun _ => 1)
  have pos : 0 < w.linear x z := by
    rw [w.linear_apply]
    have e : z.Effective := fun y hy => by rw [hz y hy]; simp
    refine (w.wing_pos h.dim e x).2.mpr ⟨p,ht,?_,?_⟩
    · rw [← one p ht,genericPoint_closure]
      trivial
    · rw [hz p ht]; simp
  refine ⟨(w.linear x z)⁻¹ • z, ?_, fun c => ?_⟩
  · rw [← w.linear_apply,map_smul,smul_eq_mul,inv_mul_cancel₀ pos.ne']
  let q := ECy.coeff p c
  have scale : c = q • z := by
    apply ECy.ext_coeff h.charted h.dim
    intro y hy
    rw [(one y hy).symm.trans (one p ht),map_smul,hz p ht,smul_eq_mul,mul_one]
  rw [scale,← w.linear_apply,map_smul,smul_eq_mul]
  refine ⟨by rw [smul_smul,mul_inv_cancel_right₀ pos.ne'], ?_⟩
  rw [mul_nonneg_iff_of_pos_right pos]
  constructor
  · intro e
    simpa only [map_smul,hz p ht,smul_eq_mul,mul_one] using e p ht
  · intro hq y hy
    rwa [map_smul,hz y hy,smul_eq_mul,mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

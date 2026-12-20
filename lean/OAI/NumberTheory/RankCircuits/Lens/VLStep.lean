/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.RadialModel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
variable {X : C.Obj} {Y : H.Obj} {B : G.R} {R : X.Sub → Y.Sub}
variable {s : Slot} {P : RadialView X} {E : RadialView Y}
open HX.Obj

namespace VLStep
variable {V W L M : Y.Sub}

omit [H.Rolls] in
theorem increment (V : Y.Sub) (m : M ≤ L) :
    V.leak M - V.leak L = (V ⊓ L).leak M := by
  rw [sub_eq_iff_eq_add,add_comm,← Sub.leak_inf,inf_eq_right.mpr m]

omit [H.Rolls] in
theorem mono (m : M ≤ L) (vw : V ≤ W) :
    V.leak M - V.leak L ≤ W.leak M - W.leak L := by
  rw [increment _ m, increment _ m]
  exact Sub.leak_mono_left (inf_le_inf_right _ vw) _

theorem depth (V : Y.Sub) (m : M ≤ L) {d : G.R} (roll : L.roll d ≤ M) :
    V.leak M - V.leak L ≤ V.depth d := by
  rw [increment _ m]
  apply le_trans (Sub.leak_anti_right _
    ((Sub.roll_mono d (inf_le_right (a:=V))).trans roll))
  rw [Sub.leak,inf_eq_right.mpr (Sub.roll_le_self ..),← Sub.depth]
  rw [Sub.depth_ker,Sub.depth_ker]
  exact Sub.dim_mono (inf_le_inf_right _ inf_le_left)

omit [H.Rolls] in
theorem project (m : M ≤ L) {e : Y ⟶ₕ Y}
    (drop : (Hom.id Y - e).image L ≤ M) (eVW : e.image V ≤ W) :
    V.leak M - V.leak L ≤ W.leak M - W.leak L := by
  rw [increment _ m,increment _ m]
  have sub : V ⊓ L ≤ W ⊓ L ⊔ M := by
    intro a x hx; obtain ⟨xv,xl⟩ := Sub.mem_inf.mp hx
    have x' : x - e x ∈ₕ M := by simpa using Hom.map_mem drop xl
    rw [Sub.mem_sup]
    refine ⟨e x,Sub.mem_inf.mpr ⟨Hom.map_mem eVW xv,?_⟩,_,x',add_sub_cancel ..⟩
    simpa using L.sub_mem xl (m x')
  apply le_trans (Sub.leak_mono_left sub _)
  simp [Sub.sup_leak]

end VLStep

namespace RadialModel
variable {Q : Y.Sub} {U : X.Sub} {x : ℝˢ} {l r : G.R}

/-- If Q is confined to suffix on prefix x, charge as though only the suffix
for objects supported on that prefix. -/
theorem leak_sup_eq (h : RadialModel B R s P E)
    (q : (E x).image Q ≤ Y.rollIm l)
    (u : U ≤ (P x).range) :
    (R U).leak (Q ⊔ Y.rollIm l) = (R U).leak (Y.rollIm l) := by
  unfold Sub.leak
  have k : (E x).image (Q ⊔ Y.rollIm l) ≤ Y.rollIm l := by
    rw [Hom.image_sup,Hom.image_rollIm]
    exact sup_le q (Sub.roll_mono _ le_top)
  have e : R U ⊓ (Q ⊔ Y.rollIm l) = R U ⊓ Y.rollIm l := by
    apply le_antisymm _ (inf_le_inf_left _ le_sup_right)
    intro a z hz; obtain ⟨zu,zq⟩ := Sub.mem_inf.mp hz
    refine Sub.mem_inf.mpr ⟨zu, ?_⟩
    simpa [(h.hot.proj x).mem_range.mp (h.cut_support u zu)] using Hom.map_mem k zq
  rw [e]

theorem step_lower (h : RadialModel B R s P E)
    (l0 : 0 ≤ l) (lr : l ≤ r) (rb : r ≤ B)
    (q : (E x).image Q ≤ Y.rollIm r) (U : X.Sub) :
    (r-l) * (U ⊓ (P x).range).dim ≤
      (R U).leak (Q ⊔ Y.rollIm r) - (R U).leak (Q ⊔ Y.rollIm l) := by
  apply le_trans _ (VLStep.mono (sup_le_sup_left (Y.rollIm_anti lr) Q)
    (h.mono (inf_le_left (b:=(P x).range))))
  rw [h.leak_sup_eq q inf_le_right,
    h.leak_sup_eq (q.trans (Y.rollIm_anti lr)) inf_le_right,h.leak,h.leak]
  cash

theorem step_upper (h : RadialModel B R s P E)
    (l0 : 0 ≤ l) (lr : l ≤ r)
    (stable : (E x).image Q ≤ Q)
    (q : (Hom.id Y - E x).image (Y.rollIm l) ≤ Q) (U : X.Sub) :
    (R U).leak (Q ⊔ Y.rollIm r) - (R U).leak (Q ⊔ Y.rollIm l) ≤
      (r-l) * ((P x).image U).dim := by
  have le := sup_le_sup_left (Y.rollIm_anti lr) Q
  have drop : (Hom.id Y - E x).image (Q ⊔ Y.rollIm l) ≤ Q := by
    rw [Hom.image_sup]
    refine sup_le (Hom.image_le_iff.mpr ?_) q
    intro z hz
    simpa using Q.sub_mem hz (Hom.map_mem stable hz)
  apply le_trans (VLStep.project le (drop.trans le_sup_left) (h.cut x U))

  have roll : (Q ⊔ Y.rollIm l).roll (r-l) ≤ Q ⊔ Y.rollIm r := by
    rw [Sub.roll_sup]
    apply sup_le_sup (Q.roll_le_self _)
    change ((⊤ : Y.Sub).roll l).roll _ ≤ _
    rw [Sub.roll_roll _ l0 (sub_nonneg.mpr lr),add_sub_cancel]
    exact le_rfl
  apply le_trans (VLStep.depth _ le roll)
  rw [(h.free _).depth,max_eq_left (sub_nonneg.mpr lr)]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) (Sub.dim_nonneg _)

end RadialModel
end OAI.NumberTheory.RankCircuits.Square

module
public import OAI.NumberTheory.RankCircuits.EC.Wash
public import OAI.NumberTheory.RankCircuits.EC.Temper
public import OAI.NumberTheory.RankCircuits.EC.Dilute

/-!
# Spray theorem

Given letters' labels, after cheap perturbation, disjoint depth
divisors with local collision and height-prescribed degree.
This completes our MW packet. See also Escort.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job.Palette

open Fintype

variable {E : Env} {J : Job E} (P : J.Palette)

structure Web (I : Type*) (loss : ℝ) where
  z : I → Z
  mem : ∀ i, pr (z i) ∈ J.paint
  edge : I → I → P.Sheet → Divisor J.K
  diag : ∀ i s, edge i i s = 0
  pos : ∀ i j s, 0 ≤ edge i j s
  fair : ∀ i j s v, 0 < edge i j s v → J.Fair v
  unique : ∀ i j s k t v, 0 < edge i j s v → 0 < edge i k t v → j = k ∧ s = t
  degree : ∀ i j s, |(edge i j s).deg - E.height (pr (z i - z j)) / (P.m:ℝ)^2| ≤ loss
  meets : ∀ i j s t v, 0 < edge i j (s-t) v →
    ∃ c, v.abs c ≤ 1 ∧ ∀ q x,
      v.abs (P.eval (z i) s q x - c * J.lamp (z i - z j) x.val * P.eval (z j) t q x) ≤
        Real.exp (-edge i j (s-t) v)

variable {I : Type*} {B H : ℝ}

structure Setup (I : Type*) (B H : ℝ) where
  bk : (J.k:ℝ) ≤ B
  bm : (P.m:ℝ) ≤ B
  big : 1 ≤ H
  z : (I → Grid J.d) → I → Z
  mem : ∀ t i, pr (z t i) ∈ J.paint
  tempered : ∀ t i j, i ≠ j → J.Tempered (B^32) (J.paintN • pr (z t i - z t j))
  cost : ∀ t i, E.height (pr (z t i)) ≤ B^24 * H
  slope : ∀ t i j, z t i - z t j = (z 0 i - z 0 j) + P.m • ((t i).up - (t j).up)

private lemma setup [Fintype I] (bk : (J.k:ℝ) ≤ B) (bm : (P.m:ℝ) ≤ B)
    (bi : (card I:ℝ) ≤ B) (big : 1 ≤ H)
    (z : I → Z) (hz : ∀ i, pr (z i) ∈ J.paint)
    (budget : ∀ i, E.height (pr (z i)) ≤ H) (o : I) :
    ∃ g : P.Setup I B H,
      (∀ t, g.z t o = z o) ∧
      ∀ t i, E.height (pr (g.z t i - z i)) ≤ B^20 := by
  obtain ⟨s,m,cost,temp⟩ := J.temper bk bi (fun i ↦ J.paintN • pr (z i)) hz
  let r (t : I → Grid J.d) i := Z.frac J.paintN (s i).up + P.m • (t i).up

  have seed t i : J.paintN • pr (r t i) = s i := by
    unfold r
    rw [map_add,map_nsmul,smul_add,←map_nsmul,Z.nsmul_frac,pr_up]
    rw [mem_grid.mp ((grid _).nsmul_mem (grid_mono J.d_paint (t i).up_mem) P.m), add_zero]
  have rm t i : pr (r t i) ∈ J.paint := show J.paintN • pr (r t i) ∈ E.seed from (seed t i).symm ▸ m i
  have rc t i : E.height (pr (r t i - r t o)) ≤ B^20 := by
    have d := E.height_nsmul J.paintN (pr (r t i - r t o))
    rw [map_sub,smul_sub,seed,seed] at d
    rw [map_sub]
    mist only [d,(show 1 ≤ J.paintN from NeZero.pos J.paintN),E.height_sub_le (s i) (s o),cost i,cost o,bk,J.k_large,
      bulk (E.height (s i)) (E.height (s o))]
  refine ⟨⟨bk,bm,big,fun t i ↦ z i + (r t i - r t o), ?_,?_,?_,?_⟩,
    fun t ↦ by dsimp; abel, fun t i ↦ by dsimp; simpa using rc t i⟩
  · intro t i
    rw [map_add,map_sub]
    exact J.paint.add_mem (hz i) (J.paint.sub_mem (rm t i) (rm t o))
  · intro t i j ne
    rw [← add_sub_assoc, ← add_sub_assoc, sub_sub_sub_cancel_right,map_sub,map_add,map_add _ (z j),
      smul_sub,smul_add,smul_add,seed,seed]
    exact temp i j ne

  · intro t i
    rw [map_add]
    apply (E.height_add_le ..).trans
    mist only [budget i, rc t i, big,bk,J.k_large,
      bulk (E.height (pr (z i))) (E.height (pr (r t i - r t o)))]
  intro t i j
  simp only [r,Pi.zero_apply,smul_sub]
  abel

namespace Setup

open Classical Dilute

variable {P} (g : P.Setup I B H)

private def point (i j : I) (s : P.Sheet) (t : I → Grid J.d) := pr (P.gap (g.z t i - g.z t j) s)
private def raw (i j : I) (s : P.Sheet) (t : I → Grid J.d) := if i = j then 0 else J.pool (g.point i j s t)
private def target (i j : I) (t : I → Grid J.d) := E.height (pr (g.z t i - g.z t j)) / (P.m:ℝ)^2

private lemma point_full i j s t : g.point i j s t ∈ J.full :=
  J.main_full (P.gap_main (by rw [map_sub]; exact J.paint.sub_mem (g.mem ..) (g.mem ..)) _)

private lemma point_height i j s t :
    E.height (g.point i j s t) = g.target i j t := by
  unfold point target
  rw [eq_div_iff (show (P.m:ℝ)^2 ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne _)),
    mul_comm,←E.height_nsmul,P.gap_m]

private lemma edge_low {i j} (ne : i ≠ j) (s t) :
    g.point i j s t ≠ 0 ∧
    g.target i j t ≤ (J.pool (g.point i j s t)).deg + (B^32 + (J.k:ℝ)^7) := by
  rw [← g.point_height _ _ s]
  refine pool_lower
    (Nat.le_of_dvd (NeZero.pos _) (P.paint_mul_dvd.trans J.main_dvd))
    ?_ (g.point_full ..)
  rw [mul_smul,point,P.gap_m]
  exact g.tempered t i j ne

private lemma pos i j s t : 0 ≤ g.raw i j s t := by
  unfold raw
  split
  · exact le_rfl
  · exact J.pool_nonneg (g.point_full ..) (g.edge_low ‹_› s t).1

include g in
private lemma b100 : 100 ≤ B := le_trans (by exact_mod_cast J.k_large) g.bk

private lemma err i j s t :
    |(g.raw i j s t).deg - g.target i j t| ≤ B^34 := by
  unfold raw
  split
  · subst j
    simpa [target] using (show 0 ≤ B^34 by positivity)
  · obtain ⟨n,l⟩ := g.edge_low ‹_› s t
    have h := J.pool_height (g.point_full ..) n
    rw [g.point_height] at h
    have big : 2 * B^32 ≤ B^34 := by mist only [g.b100]
    have little : (J.k:ℝ)^7 ≤ B^32 := by mist only [g.bk,g.b100]
    rw [abs_le]
    constructor <;> linarith only [h,l,big,little,pow_nonneg (Nat.cast_nonneg (α := ℝ) J.k) 7]

private lemma high i j s t : (g.raw i j s t).deg ≤ B^36 * H := by
  apply le_trans (sub_le_iff_le_add.mp (abs_le.mp (g.err i j s t)).2)
  have ht : g.target i j t ≤ B^26 * H := by
    rw [target,map_sub]
    mist only [show 1 ≤ P.m from NeZero.pos P.m,E.height_sub_le (pr (g.z t i)) (pr (g.z t j)),
      g.cost t i,g.cost t j,g.b100,g.big,
      bulk (E.height (pr (g.z t i))) (E.height (pr (g.z t j)))]
  apply (bulk ..).trans
  mist only [ht,g.b100,g.big]

private lemma support {i j s t v} (h : 0 < g.raw i j s t v) :
    J.Fair v ∧ E.rho (J.world v) (g.point i j s t) = Real.exp (-g.raw i j s t v) := by
  unfold raw at h ⊢
  split at h
  · simp at h
  · rw [ite_eq_right ‹¬ _›]
    exact ⟨J.fair_of_pool h,J.pool_exp (g.point_full ..) (g.edge_low ‹_› s t).1 (J.fair_of_pool h)⟩

private lemma tie {i j s t s' t' v} (h : 0 < g.raw i j s t v) (h' : 0 < g.raw i j s' t' v)
    {X} (mem : X ∈ grid J.fullN) (e : g.point i j s t - g.point i j s' t' = X) : X = 0 := by
  subst X
  by_contra n
  mist only [h,h',(g.support h).2,(g.support h').2,
    (g.support h).1.coin,J.rho_grid (J.world v) mem n]

private def spin (j : I) (r : Grid J.d) : Equiv.Perm (I → Grid J.d) :=
  Equiv.addRight (fun k ↦ if k = j then r else 0)

private lemma swing (i j s k r t) :
    g.point i j s (spin k r t) = g.point i j s t +
      ((if i = k then r.val else 0) - if j = k then r.val else 0) := by
  unfold point gap
  rw [g.slope (spin k r t),g.slope t]
  simp [spin,apply_ite Subtype.val]
  abel

variable [Fintype I]

include g in
omit [Fintype I] in
private lemma budget : 0 ≤ B^36 * H := by mist only [g.big]

private lemma light i j s k r (ne : (j,s) ≠ (k,r)) :
    Light (Grid J.d) (B^36 * H) (fun t ↦ g.raw i j s t ⊓ g.raw i k r t) := by
  rcases eq_or_ne j k with rfl|jk
  · refine light_disjoint _ g.budget ?_
    intro t v h h'
    have eq := g.tie h h'
      (grid_mono (P.m_dvd.trans J.main_dvd) ((grid _).sub_mem s.prop r.prop))
      (by simp [point,gap])
    exact ne (by rw [show s = r from Subtype.ext (sub_eq_zero.mp eq)])
  rcases eq_or_ne i k with rfl|ik
  · exact light_disjoint _ g.budget (fun _ _ _ h ↦ by simp [raw] at h)
  refine light_swing _ (g.high i j s) (g.pos i j s) (g.pos i k r) (spin k) ?_ ?_
  · intro a t
    simp [raw,g.swing,ik,jk]
  intro t v a b h h'
  apply Eq.symm
  exact Subtype.ext (sub_eq_zero.mp (g.tie h h'
    (grid_mono (J.d_dvd.trans J.main_dvd) ((grid _).sub_mem b.prop a.prop))
    (by simp [g.swing,ik]; abel)))

private lemma weave (bi : (card I:ℝ) ≤ B) :
    ∃ t, ∃ w : P.Web I (B^50 * (1 + H / (J.d:ℝ)^2)), w.z = g.z t := by
  obtain ⟨t,d,pos,le,lo,dis⟩ := trim (Grid J.d) g.budget
    (fun e : I × I × P.Sheet ↦ g.raw e.1 e.2.1 e.2.2)
    (fun e f ↦ e.1 = f.1 ∧ e.2 ≠ f.2)
    (fun _ _ ↦ g.pos _ _ _ _)
    (by rintro ⟨i,j,s⟩ ⟨i',k,r⟩ ⟨eq,n⟩; change i = i' at eq; subst i'; exact g.light _ _ _ _ _ n)

  refine ⟨t,{ z := g.z t, mem := g.mem t, edge := fun i j s ↦ d (i,j,s)
              diag := fun i s ↦ le_antisymm (by simpa [raw] using le (i,i,s)) (pos _)
              pos := fun _ _ _ ↦ pos _
              fair := fun i j s _ h ↦ (g.support (h.trans_le (le (i,j,s) _))).1
              unique := ?_, degree := ?_, meets := ?_ }, rfl⟩
  · intro i j s k r v h h'
    by_contra n
    exact dis (i,j,s) (i,k,r) ⟨rfl,by simpa using n⟩ v h h'

  · intro i j s
    change |(d (i,j,s)).deg - g.target i j t| ≤ _
    refine (abs_sub_le _ (g.raw i j s t).deg _).trans ?_
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Divisor.deg_mono (le (i,j,s))))]
    refine (add_le_add (sub_le_iff_le_add'.mpr (lo (i,j,s))) (g.err i j s t)).trans ?_
    rw [card_prod,card_prod,Grid.card,Grid.card,mul_add,mul_one,add_comm (B^50)]
    exact add_le_add (by mist only [bi,g.bm,g.b100,g.big]) (by mist only [g.b100])
  intro i j s r v h
  have hv := h.trans_le (le (i,j,s-r) v)
  obtain ⟨f,rho⟩ := g.support hv
  let : Mist.Ultra (J.world v).v := by
    obtain ⟨p,_,e,rfl⟩ := f; unfold world; infer_instance
  obtain ⟨c,hc,a⟩ := P.wash (w := J.world v) f.coin (g.mem t i) (g.mem t j) (s' := s) (s := r) (by
    change E.rho _ (g.point ..) < _
    rw [rho,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hv)
  refine ⟨c,(J.world_v v c) ▸ hc,fun q x ↦ ?_⟩
  rw [←J.world_v,map_sub]
  exact (a q x).sub.trans (rho.le.trans (Real.exp_le_exp.mpr (neg_le_neg (le (i,j,s-r) v))))

end Setup

/-- MW packet-edge theorem. B should cover job/packet params k,m,cardinality.
o is the core index with label to stay fixed. -/
theorem spray [Fintype I] (bk : (J.k:ℝ) ≤ B) (bm : (P.m:ℝ) ≤ B)
    (bi : (card I:ℝ) ≤ B) (big : 1 ≤ H)
    (z : I → Z) (hz : ∀ i, pr (z i) ∈ J.paint)
    (budget : ∀ i, E.height (pr (z i)) ≤ H) (o : I) :
    ∃ w : P.Web I (B^50 * (1 + H / (J.d:ℝ)^2)),
      w.z o = z o ∧ ∀ i, E.height (pr (w.z i - z i)) ≤ B^20 := by
  obtain ⟨g,core,cost⟩ := P.setup bk bm bi big z hz budget o
  obtain ⟨t,w,e⟩ := g.weave bi
  exact ⟨w,by rw [e]; exact ⟨core t,cost t⟩⟩

end OAI.NumberTheory.RankCircuits.EC.Job.Palette

module

public import OAI.NumberTheory.Langlands.Probe.Addenda
public import OAI.NumberTheory.Langlands.Trails
public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Probe.MeshPlans
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Top patch proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

namespace March

open SubLine Filter
variable {ι : Type} [Finite ι] (d : ι → ℕ) {s : Set (ι → ℚ)}
attribute [local instance] Slab.send_add

lemma tipParts (x y : ι → ℚ) (lt : ∀ i, x i < y i) :
    ∃ p : March, ∀ k, ∃ a, box d a ⊆ p.part (Set.Icc x y) k ∧
      p.part (Set.Iic y) k ⊆ Set.Iic (lid d a) := by
  have small (i) : ∀ᶠ k in atTop, d i / ((k:ℕ).factorial : ℚ) ≤ y i - x i := by
    obtain ⟨m,hm⟩ := exists_nat_gt ((d i : ℚ) / (y i - x i))
    filter_upwards [eventually_ge_atTop m] with k hk
    apply (div_le_iff₀ (by exact_mod_cast k.factorial_pos)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr (lt i))).mp (hm.le.trans
      (Nat.cast_le.mpr (hk.trans (Nat.self_le_factorial k))))

  obtain ⟨m,h⟩ := eventually_atTop.mp ((basic.level y).and (eventually_all.mpr small))
  refine ⟨fromN m, fun k => ?_⟩
  obtain ⟨⟨b,rfl⟩,e⟩ := h (k+m) (by omega)
  let a := fun i => b i - d i
  have ab : lid d a = b := funext fun _ => sub_add_cancel _ _
  refine ⟨a, fun z hz => ⟨?_, (ord basic _).mpr
    ((show z ≤ lid d a from fun i => (hz i).2).trans ab.le)⟩,
    by rw [ab]; exact fun _ => (ord basic _).mp⟩
  refine le_trans ?_ ((ord basic (k+m)).mpr (show a ≤ z from fun i => (hz i).1))
  intro i
  have hi := e i
  rw [Zoom.ints_level] at hi ⊢
  change _ ≤ (Zoom.factorial ι (k+m)).index _ _ - _ at hi
  change _ ≤ (Zoom.factorial ι (k+m)).index _ _
  rw [Zoom.factorial_index] at hi ⊢
  simpa [a,sub_div] using le_sub_comm.mp hi

universe u

variable [MoritaLaw] [VertexLaw.{u}] {T : DGCat.{u}} [Stable T] {d}

theorem ran {t : Set (ι → ℚ)} {x y : ι → ℚ}
    (lt : ∀ i, x i < y i) (start : Set.Icc x y ⊆ s) (sub : s ⊆ t) (top : t ⊆ Set.Iic y)
    (X : (SubLine.cat d t T).Obj) (Y : (Probe.cat ℚ d T).Obj) :
    BijHom (trim d sub T).h X ((restrict d t T).obj Y) := by
  obtain ⟨p,hp⟩ := tipParts d x y lt
  have q (k) : p.part s k ⊆ p.part t k := Set.preimage_mono sub
  refine Strict.QPair.bij (((p.incPart d t).sweep.valid T).compare
    ((p.incPart d s).sweep.valid T) _ (fun k => trim d (q k) T)
    (fun k => ?_) (fun k => ?_))
  · change (trim d (q k) T).comp (lin.restrict (p.leg d t k) T) =
      (lin.restrict (p.leg d s k) T).comp _
    unfold trim widenMap lin.restrict
    rw [← Shape.Hom.comp_pull, ← Shape.Hom.comp_pull, ← Strict.comp_bar, ← Strict.comp_bar]
    rfl
  · obtain ⟨a,h,g⟩ := hp k
    change (trim d (q k) T).QPair _
      (((lin.restrict (Slab.send d (p.zoom _ k).ints (t := t) .rfl) T).comp (restrict d t T)).obj Y)
    erw [Slab.send_restrict,Strict.qpair_iff_l]
    exact fun _ _ => Slab.box_ran T (a := a) (fun _ hz => start (h hz)) (q k)
      (fun _ hz => g (top hz)) _ (((p.zoom ι k).ints.res d T).obj Y)

end March

universe u

theorem tipAPI [MoritaLaw] [VertexLaw.{u}] : SubLine.TipAPI.{u} where
  ran lt start sub top := fun X Y => March.ran lt start sub top X Y

end OAI.NumberTheory.Langlands.Probe

/-!
# Aperture proof

We compare arrow ranks from below (see `ApertureAPI`) by factoring
through an 'image' at a slightly lower floor. The point of the
shift is that when we map to a mesh, the mono and epi properties
of the factorization are preserved *at slightly different floors*.
To make ends meet, use some margin on sources and targets; the stable
strategy is to compare mass of the middle object, costing a fixed
factor depending on the margin. We can even discard the source
requirement via precomposition, at the cost of shifting floor a little
more.
-/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι : Type} {d : ι → ℕ}
  {C D A : TriCat.{0}} {P : Price A} {V : Price C} {Q : Price D}
  {Δ : (ι → ℤ) → D ⥤ A}

/-- Simultaneous pointwise rank-to-mass factorization. -/
lemma Boxed.factor (b : Boxed d Δ) {x} {p ε : ℝ} (hp : 0 < ε) (hs : ε < 1)
    {X Y : D} (f : X ⟶ Y)
    (hi : ∀ y ∈ box d x, P.Ge (p + ε) ((Δ y).obj X))
    (lo : ∀ y ∈ box d x, P.Low (p + 1 - ε) ((Δ y).obj Y)) :
    ∃ (I : D) (q : X ⟶ I) (j : I ⟶ Y), q ≫ j = f ∧
      ∀ y ∈ box d x, P.mass ((Δ y).obj I) ≤ ε⁻¹ * P.rk p ((Δ y).map f) := by
  obtain ⟨F, i, t⟩ := D.fiber f
  obtain ⟨H,L,⟨a,_,cut⟩,h,l⟩ := b.cut x P.toCuts p F
  obtain ⟨I, q, v⟩ := D.cone (a ≫ i)
  obtain ⟨_, j, tri, _, eq⟩ := cut.oct t v
  obtain ⟨Z, s⟩ := D.exists_susp L
  obtain ⟨_, tr⟩ := tri.rot s
  refine ⟨I,q,j,eq,fun y m => ?_⟩
  have hy := h y m
  have ly := (P.low_susp (s.map (b.exact y))).mpr (l y m)
  have v' := b.exact y v
  have tr' := b.exact y tr
  rw [← eq, Functor.map_comp, P.rk_epi_mono (P.rk_epi_of_high v' hy) (P.rk_mono_of_low tr' ly)]
  exact P.mass_le_r_margin hp hs
    ⟨P.ge_right v'.ext (hi y m) (P.high_ge hy) (by linarith),
      P.low_left tr'.ext (lo y m) ly (by linarith)⟩

/-- The key step, for one mesh and one box far enough right. -/
lemma MeshMatch.aperture [Fintype ι] {z : ι → ℂ} {k : ℝ}
    {F : C ⥤ D} (m : MeshMatch V Q F k)
    {cost : ℝ → ℝ} (a : MeshAccuracy d Δ P Q z k cost) (b : Boxed d Δ)
    (hz : z ∈ upper) (far : right d z (realInt 0) ≤ k)
    {R : ℝ} (near : Near z 0 R)
    (kp : 0 < k) (ks : k ≤ 1/16) {p q : ℝ} (pq : q + 10*k ≤ p)
    {X Y : C} (f : X ⟶ Y)
    (lo : ∀ y ∈ box d 0, P.Low (q + 1 - 10*k) ((Δ y).obj (F.obj Y)))
    {e : ℝ} (he : 0 ≤ e)
    (bd : ∀ y ∈ box d 0, P.rk q ((Δ y).map (F.map f)) ≤ e) :
    V.rk p f ≤ (2 * k⁻¹ * cost R * k⁻¹) * e := by
  -- truncate source
  obtain ⟨high,low,u,o,t⟩ := V.cut p X
  have ep : V.rk p u = V.r p X := by
    have l := V.rk_le_target p o
    rw [V.r_low low] at l
    linarith [V.rk_add p t, V.rk_nonneg p o]

  -- factor
  obtain ⟨I,w,j,fac,⟨G,_,v,hg⟩,_,_,tr,l⟩ := V.factor (q + 4*k) (u ≫ f)

  -- middle object high and low on mesh
  have ihi : V.Ge (q + 10*k) I :=
    V.ge_right v.ext ((V.high_ge high).weaken pq) (V.high_ge hg) (by linarith)
  have mqhi := m.sends.ge ihi
  have mqlo := m.sends.low l
  have mqy := a.recover_low 0 lo
  have band : Q.Icc ((q + 5*k)+k) ((q + 5*k)+1-k) (F.obj I) :=
    ⟨mqhi.weaken (by linarith),
      Q.low_left (m.exact tr).ext (Q.low_mono mqy (by linarith)) mqlo (by linarith)⟩

  -- rank epi property survives on evaluations, at q
  have angle y (ym : y ∈ box d 0) : right d z (realInt y) ≤ k :=
    (right_anti d hz (fun i => Int.cast_le.mpr (ym i).1)).trans far
  have jbd y (ym : y ∈ box d 0) : P.rk q ((Δ y).map (F.map j)) ≤ e := by
    have gh : P.High q ((Δ y).obj (F.obj G)) :=
      a.eval_ge y (m.sends.ge (V.high_ge hg)) (by linarith [angle y ym])
    rw [← P.rk_comp_of_high (b.exact y (m.exact v)) gh,
      ← Functor.map_comp, ← Functor.map_comp, fac, F.map_comp, Functor.map_comp]
    exact (P.rk_comp_le_right ..).trans (bd y ym)
  obtain ⟨N,r,s,fr,bN⟩ := b.factor kp (by linarith) (p := q) (P := P) (x := 0) (F.map j)
    (fun y ym => (a.eval_ge y mqhi).weaken (by linarith [angle y ym]))
    (fun y ym => P.low_mono (lo y ym) (by linarith))

  -- rank mono survives on mesh at q+5k. Chain all costs.
  have bdN : Q.r (q + 5*k) (F.obj I) ≤ cost R * (k⁻¹ * e) := by
    rw [← Q.rk_mono_of_low (m.exact tr) (Q.low_mono mqlo (by linarith)), ← fr]
    refine (Q.rk_mass_middle ..).trans (a.recover_mass near _ (by positivity) (fun y ym => ?_))
    exact (bN y ym).trans (mul_le_mul_of_nonneg_left (jbd y ym) (by positivity))
  rw [← V.rk_comp_epi ep, ← fac, mul_assoc, mul_assoc, mul_assoc]
  refine (V.rk_mass_middle ..).trans ((m.recover I).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact (Q.mass_le_r_margin kp (by linarith) band).trans
    (mul_le_mul_of_nonneg_left bdN (by positivity))

lemma aperture_right [Fintype ι] (d : ι → ℕ) {z : ι → ℂ} (hz : z ∈ upper)
    {k : ℝ} (kp : 0 < k) (L : ι → ℚ) :
    ∃ x ≥ L, right d z (real x) ≤ k := by
  let c := ((dim d : ℝ) + 1) / k
  have cp : 0 < c := by unfold c; positivity
  choose x b using fun i => exists_rat_gt (max (L i : ℝ) (c * (z i).im - (z i).re))
  refine ⟨x,fun i => Rat.cast_le.mp (max_lt_iff.mp (b i)).1.le, ?_⟩
  calc
    _ ≤ ∑ i, (d i : ℝ) * c⁻¹ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (angle_far (hz i) cp (sub_le_iff_le_add.mp (max_lt_iff.mp (b i)).2.le)) (by positivity)
    _ = (dim d : ℝ) * c⁻¹ := by rw [← Finset.sum_mul, dim]; push_cast; rfl
    _ ≤ k := by rw [← div_eq_mul_inv, div_le_iff₀ cp, mul_comm k, div_mul_cancel₀ _ kp.ne']; linarith

theorem apertureAPI_of_forecast
    [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] : ApertureAPI where
  aperture {_} _ d {z} hz {δ} hp L := by
    obtain ⟨B,c,p,h⟩ := exists_slippage_table d (rate d)
    let k := min (δ / 10) (1/16)
    have kp : 0 < k := lt_min (by positivity) (by norm_num)
    have kd : 10 * k ≤ δ := by linarith [show k ≤ δ / 10 from min_le_left ..]
    obtain ⟨x,xL,far⟩ := aperture_right d hz kp L
    obtain ⟨u,origin,ht,-⟩ := Zoom.exists_at hz x (B.height_pos k)
    obtain ⟨R,near,-⟩ := exists_temperate (u.param z) 0
    have huz := u.param_mem hz
    have far' : right d (u.param z) (realInt 0) ≤ k := by rwa [u.param_right_zero, origin]
    have high i := (p k).trans (ht i)
    have sl := h k kp _ ht

    refine ⟨((box_finite d 0).image u.index).toFinset, 2*k⁻¹*B.cost k R*k⁻¹, ?_,
      by have := B.cost_pos k R; positivity, ?_⟩
    · intro t m
      obtain ⟨y,ym,rfl⟩ := (Set.Finite.mem_toFinset _).mp m
      refine xL.trans (fun i => ?_)
      rw [u.index_apply, origin]
      exact le_add_of_nonneg_left (mul_nonneg (u.pos i).le
        (Int.cast_nonneg (box_zero.mp ym i).1))
    intro D _ P V v pc p q pq X Y f low e he bd
    have mf := meshForecast d (A := D) ⟨P,pc⟩
    have mm := (mf.from_view v u hz).matching (slippage_nonneg d huz) sl
    rw [funext (c k)]
    refine mm.aperture (mf.accuracy high (le_min_iff.mp sl).1)
      (BoxedAPI.boxed d D) huz far' near kp (min_le_right ..) (q := q) (by linarith) f ?_ he ?_
    · intro y ym
      have t := low _ ((Set.Finite.mem_toFinset _).mpr ⟨y,ym,rfl⟩)
      rw [tests, ← u.eval_mesh] at t
      exact P.low_mono t (by linarith)
    · intro y ym
      have t := bd _ ((Set.Finite.mem_toFinset _).mpr ⟨y,ym,rfl⟩)
      rw [tests, ← u.eval_mesh] at t
      exact t

end OAI.NumberTheory.Langlands.Probe

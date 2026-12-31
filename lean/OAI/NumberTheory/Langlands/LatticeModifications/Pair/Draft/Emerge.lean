module

public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft.Receive

/-!
# Reaching tests in the haze

A row presentation with bounds at a corner propagates across all
reached tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

variable {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E] [Serre.Available.{0}]

lemma arrow_zero (x y : ℕ → E) :
    haze.arrow (fun i => (0 : Mor (x i) (y i))) = 0 :=
  (haze.arrow_eq_zero _).mpr (by simp)

lemma arrow_sum {x y : ℕ → E} {I : Type} (f : I → ∀ n, Mor (x n) (y n)) (s : Finset I) :
    haze.arrow (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, haze.arrow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arrow_zero]
  | insert _ _ h ih => simp only [Finset.sum_insert h,Gauge.arrow_add,ih]

lemma arrow_epic {x y : ℕ → E} (f : ∀ n, Mor (x n) (y n)) (h : ∀ n, (f n).Epic) :
    (haze.arrow f).Epic := by
  rw [(haze.cost_faithful _).epic_iff, Gauge.rk_arrow,Gauge.cost_obj]
  exact congrArg _ (funext fun n => (len_faithful E).epic_iff.mp (h n))

variable {F G H : AF D.ac E} {X Y Z : ℕ → D}

lemma act_ray (a : AT F G) (f : ∀ n, X n ⟶ Y n) (x) :
    ray G f (stem a X x) = stem a Y (ray F f x) := by
  rw [← Mor.seq_apply,stem_ray,Mor.seq_apply]

variable {f : ∀ n, X n ⟶ Y n} {q : ∀ n, Y n ⟶ Z n}

lemma ray_zero (F : AF D.ac E) (e : ∀ n, f n ≫ q n = 0) :
    ray F f ≫ₐ ray F q = 0 := by
  rw [ray_comp]
  refine (haze.arrow_congr ?_).trans (arrow_zero _ _)
  intro n
  dsimp only
  rw [e]
  exact F.map_zero ..

lemma right_mk (e : ∀ n, f n ≫ q n = 0)
    (h : ∀ y, ray F q y = 0 → ∃ x, ray F f x = y)
    (epi : (ray F q).Epic) : Right (ray F f) (ray F q) := by
  refine ⟨fun y => ⟨h y,?_⟩,epi⟩
  rintro ⟨x,rfl⟩
  rw [← Mor.seq_apply,ray_zero F e,Mor.zero_apply]

lemma right_span {I : Type} [Fintype I] (x : I → AF D.ac E)
    (e : ∀ n, f n ≫ q n = 0)
    (a : ∀ i, AT F (x i)) (b : ∀ i, AT (x i) F)
    (total : ∀ t, ∑ i, (a i).app t ≫ₐ (b i).app t = aid _)
    (h : ∀ i, Right (ray (x i) f) (ray (x i) q)) :
    Right (ray F f) (ray F q) := by
  have t (W : ℕ → D) y : ∑ i, stem (b i) W (stem (a i) W y) = y := by
    have j : ∑ i, stem (a i) W ≫ₐ stem (b i) W = aid _ := by
      unfold stem
      simp_rw [← Gauge.arrow_seq]
      rw [← arrow_sum]
      exact (haze.arrow_congr (fun n => total _)).trans (haze.arrow_aid _)
    simp_rw [← Mor.seq_apply]
    rw [← Mor.sum_apply,j,Mor.aid_apply]
  refine right_mk e ?_ ?_
  · intro y hy
    choose w hw using fun i => ((h i).exact (stem (a i) Y y)).mp (by rw [act_ray,hy]; simp)
    exact ⟨∑ i, stem (b i) X (w i),by simp only [Mor.map_sum,act_ray,hw,t]⟩
  · intro z
    choose y hy using fun i => (h i).epic (stem (a i) Z z)
    exact ⟨∑ i, stem (b i) Y (y i),by simp only [Mor.map_sum,act_ray,hy,t]⟩

lemma right_lace
    (e : ∀ n, f n ≫ q n = 0) (a : AT F G) (b : AT G H)
    (k : (ray F q).Epic) (h : Right (ray G f) (ray G q))
    (end₁ : ∀ n, ExactA (a.app (D.pack (Z n))) (b.app _))
    (end₂ : ∀ n, (b.app (D.pack (Z n))).Epic)
    (nil : ∀ n, a.app (D.pack (Y n)) ≫ₐ b.app _ = 0)
    (epi : ∀ n, (b.app (D.pack (Y n))).Epic) :
    Right (ray H f) (ray H q) := by
  have d : ExactA (stem a Z) (stem b Z) := haze.arrow_exact end₁
  have w : stem a Y ≫ₐ stem b Y = 0 :=
    (haze.arrow_seq ..).symm.trans ((haze.arrow_congr nil).trans (arrow_zero ..))
  refine right_mk e ?_ ?_
  · intro y hy
    obtain ⟨z,rfl⟩ := (show (stem b Y).Epic from arrow_epic _ epi) y
    rw [act_ray] at hy
    obtain ⟨u,hu⟩ := (d _).mp hy
    obtain ⟨v,rfl⟩ := k u
    obtain ⟨x,hx⟩ := (h.exact (z - stem a Y v)).mp (by rw [Mor.map_sub,act_ray,hu,sub_self])
    exact ⟨stem b X x,by rw [act_ray,hx,Mor.map_sub,← Mor.seq_apply,w,Mor.zero_apply,sub_zero]⟩
  · exact .of_seq (f := stem b Y) (by rw [stem_ray]; exact h.epic.seq (arrow_epic _ end₂))

lemma right_budget (e : ∀ n, f n ≫ q n = 0)
    (k : (ray F q).Epic) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (b : ∀ n, len E (F.sample (Y n)) ≤ len E (F.sample (Z n)) +
      (len E).rk (F.onTri (f n)) + r n) :
    Right (ray F f) (ray F q) := by
  refine ⟨ExactA.iff_range.mpr ?_,k⟩
  have i := Mor.range_le_ker_iff.mpr (ray_zero F e)
  let ℓ := haze.cost (fun _ => E)
  refine (haze.cost_faithful _).sb_eq i (le_antisymm (ℓ.sb_mono i) ?_)
  have d : ℓ (run F Y) ≤ ℓ (run F Z) + ℓ.rk (ray F f) := by
    have v := haze.le b
    rw [Gauge.bar_add,bar_zero_of hr,add_zero,Gauge.bar_add] at v
    unfold ray ℓ run
    rw [Gauge.cost_obj,Gauge.cost_obj,Gauge.rk_arrow]
    exact v
  refine le_of_add_le_add_right (a := ℓ.rk (ray F q)) ?_
  change ℓ.sb _ + ℓ.rk _ ≤ ℓ.rk _ + _
  rw [ℓ.ker_add_rk,(haze.cost_faithful _).epic_iff.mp k,add_comm]
  exact d

theorem Reaches.right {T : D} {q : ∀ n, Y n ⟶ T}
    (h : Reaches q F G) (e : ∀ n, f n ≫ q n = 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (b : ∀ n, len E (F.sample (Y n)) ≤ len E (F.sample T) +
      (len E).rk (F.onTri (f n)) + r n)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Right (ray G (fun i => f (k i))) (ray G (fun i => q (k i))) := by
  have z i := e (k i)
  induction h with
  | corner h =>
    exact right_budget z (ray_epic _ h hk) (hr.comp hk) (fun _ => b _)
  | @iso x y _ p ih =>
    exact right_span (fun _ : Unit => x) z (fun _ => p.inv) (fun _ => p.hom)
      (by simp) (fun _ => ih)
  | @sum I _ x _ ih =>
    let := Fintype.ofFinite I
    let a (i) : AT (sumAF x) (x i) := ⟨fun _ => bipro.proj _ i, fun _ => bipro.map_proj ..⟩
    let c (i) : AT (x i) (sumAF x) :=
      ⟨fun T => bipro.incl (fun j => x j T) i,
       fun f => (bipro.incl_map (fun j => (x j).map f) i).symm⟩
    exact right_span x z a c (fun _ => bipro.total _) ih
  | lace a c g _ p q s t ih =>
    exact right_lace z a c (ray_epic _ g hk) ih (fun _ => p) (fun _ => q)
      (fun _ => s _) (fun _ => t _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

/-!
# Accumulating relations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
variable {s : Format} {E : Ac.{0}} [Abel E] [Measured E] {R : Screen s D E}
variable [Serre.Available.{0}]

variable {p : AF D.ac E} {T : D} {B : ℕ → C} {q : ∀ n, F.obj (B n) ⟶ T}

structure Slip (R : Screen s D E) (F : C ⥤ D) (p : AF D.ac E)
    {B : C} (q : F.obj B ⟶ T) (r : ℝ) where
  A : C
  f : A ⟶ B
  pos : R.Pos (F.obj A)
  nil : F.map f ≫ q = 0
  bound : len E (p.sample (F.obj B)) ≤ len E (p.sample T) +
      (len E).rk (p.onTri (F.map f)) + r

omit [Serre.Available.{0}] in
lemma Slip.combine (good : R.grid.Good) (ex : TriCat.Exact F)
    {X Y : C} {q : F.obj X ⟶ T} {q' : F.obj Y ⟶ T} {r r' : ℝ}
    (s : Slip R F p q r) (t : Slip R F p q' r')
    (v : X ⟶ Y) (e : F.map v ≫ q' = q) :
    ∃ u : Slip R F p q' r', ∃ w, s.f ≫ v = w ≫ u.f := by
  let f := biprod.desc (s.f ≫ v) t.f
  have : F.Additive := ex.additive
  have nil : F.map f ≫ q' = 0 := by
    have m : f = biprod.fst ≫ s.f ≫ v + biprod.snd ≫ t.f := by ext <;> simp [f]
    simp [m,e,s.nil,t.nil]
  have rk : (len E).rk (p.onTri (F.map t.f)) ≤ (len E).rk (p.onTri (F.map f)) := by
    rw [← show biprod.inr ≫ f = t.f from biprod.inr_desc .., F.map_comp,AF.onTri_comp]
    exact (len E).rk_seq_le_right ..
  have pos : R.Pos (F.obj (s.A ⊞ t.A)) :=
    good.ext s.pos t.pos (ex (C.biprod_tri ..)).ext
  exact ⟨⟨_,f,pos,nil,t.bound.trans (by gcongr)⟩,biprod.inl,(biprod.inl_desc ..).symm⟩

omit [Serre.Available.{0}] in
lemma Template.pile (h : Template F R p q) (good : R.grid.Good) (ex : TriCat.Exact F)
    (r : ℕ → ℝ) (pos : ∀ i, 0 < r i) :
    ∃ s : ∀ n, Slip R F p (q n) (r n), ∀ n m, n ≤ m →
      ∃ v, F.map v ≫ q m = q n ∧ ∃ u, (s n).f ≫ v = u ≫ (s m).f := by
  have a n : Nonempty (Slip R F p (q n) (r n)) := by
    obtain ⟨_,_,x,y,z⟩ := h.relation n _ (pos n)
    exact ⟨⟨_,_,x,y,z⟩⟩
  choose v e using h.step
  choose next w hw using fun n (s : Slip R F p (q n) (r n)) =>
    s.combine good ex (a (n+1)).some _ (e n)
  let s : ∀ n, Slip R F p (q n) (r n) := Nat.rec (a 0).some next
  refine ⟨s,fun n m r => ?_⟩
  induction m,r using Nat.le_induction with
  | base => exact ⟨𝟙 _, by simp, 𝟙 _, by simp⟩
  | succ m _ ih =>
    obtain ⟨x,hx,y,hy⟩ := ih
    refine ⟨x ≫ v m,by simp [e,hx],y ≫ w m (s m),?_⟩
    rw [← Category.assoc,hy,Category.assoc,hw,← Category.assoc]

theorem Template.lanes (h : Template F R p q) (good : R.grid.Good) (ex : TriCat.Exact F) :
    ∃ (A : ℕ → C) (f : ∀ n, A n ⟶ B n) (v : Links B),
      Lanes R F f v ∧
      (∀ n m r, F.map (v n m r) ≫ q m = q n) ∧
      (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
        Reads R (fun i => F.map (f (k i))) (fun i => q (k i))) := by
  obtain ⟨r,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨s,u⟩ := h.pile good ex r pos
  choose v e step using u
  let f n := (s n).f
  have read (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
      Reads R (fun i => F.map (f (k i))) (fun i => q (k i)) :=
    fun l => (h.reaches l).right (fun n => (s n).nil) t (fun n => (s n).bound) hk
  refine ⟨_,f,v,⟨fun n => (s n).pos,h.source,step,?_,?_⟩,e,read⟩
  · intro k hk
    exact (read k hk).admits (const_chain R good h.target)
  · intro n m d hn l
    apply (read m (tendsto_atTop_mono d hn) l).same_iff.mpr
    unfold glint
    rw [ray_comp]
    simp_rw [e]
    exact read n hn l

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

/-!
# Comparing the lifted presentation

In the haze, a presentation satisfies the kernel condition against
any presentation reading the same cokernel. If generators are growing,
this is detectable at every index. Apply one-grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
variable {s : Format} {E : Ac.{0}} [Abel E] [Measured E] {R : Screen s D E}
variable [Serre.Available.{0}]

variable {p : AF D.ac E} {T : D}

section

variable {Y : ℕ → D} {q : ∀ n, Y n ⟶ T}

lemma generates (step : ∀ n, ∃ u, u ≫ q (n+1) = q n)
    (e : (ray p q).Epic) : Generates p q := by
  let r n := (len E).rk (p.onTri (q n))
  let b := len E (p.sample T)
  have m : Monotone r := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨u,h⟩ := step n
    dsimp only [r]
    rw [← h,AF.onTri_comp]
    exact (len E).rk_seq_le_right ..
  have t := (tendsto_atTop_ciSup m
    ⟨b,Set.forall_mem_range.mpr (fun n => (len E).rk_le_tgt _)⟩).const_sub b
  have z : haze.bar (fun n => b - r n) = 0 := by
    have l := (haze.cost_faithful _).epic_iff.mp e
    unfold ray at l
    rw [Gauge.rk_arrow,Gauge.cost_obj] at l
    exact (haze.bar_sub _ _).trans (sub_eq_zero.mpr l.symm)
  rw [tendsto_nhds_unique (t.mono_left UFrame.omega_le_atTop) ((bar_zero _).mp z)] at t
  exact t

lemma kernels {Z : D} {g : ∀ n, Y n ⟶ Z}
    (step : ∀ n, ∃ u, u ≫ q (n+1) = q n ∧ u ≫ g (n+1) = g n)
    (h : (ray p q).ker = (ray p g).ker) (n) :
    (p.onTri (q n)).ker = (p.onTri (g n)).ker := by
  classical
  have go m (r : n ≤ m) : ∃ u, u ≫ q m = q n ∧ u ≫ g m = g n := by
    induction m,r using Nat.le_induction with
    | base => exact ⟨𝟙 _,by simp⟩
    | succ m _ ih =>
      obtain ⟨u,a,b⟩ := ih
      obtain ⟨v,c,d⟩ := step m
      exact ⟨u ≫ v,by simp [a,b,c,d]⟩
  choose u a b using go
  let v m := if r : n ≤ m then u m r else 0
  have ev := (eventually_ge_atTop n).filter_mono UFrame.omega_le_atTop
  have l : ray p v ≫ₐ ray p q = ray p (fun _ => q n) := by
    rw [ray_comp]
    exact haze.arrow_congr_eventually (ev.mono fun m hm => by simp [v,hm,a])
  have r : ray p v ≫ₐ ray p g = ray p (fun _ => g n) := by
    rw [ray_comp]
    exact haze.arrow_congr_eventually (ev.mono fun m hm => by simp [v,hm,b])
  apply (dew_faithful E).sub_injective
  rw [(dew_exact E).sub_ker,(dew_exact E).sub_ker]
  change (ray p (fun _ => q n)).ker = (ray p (fun _ => g n)).ker
  rw [← l,← r,Mor.ker_seq,Mor.ker_seq,h]

theorem OneGrid.compare (o : OneGrid R) (good : R.grid.Good)
    {Z : D} {g : ∀ n, Y n ⟶ Z}
    (y : ∀ n, R.Pos (Y n)) (t : R.Pos T) (z : R.Pos Z)
    {X : ℕ → D} {f : ∀ n, X n ⟶ Y n}
    (a : Reads R f q) (b : Reads R f g)
    (step : ∀ n, ∃ u, u ≫ q (n+1) = q n ∧ u ≫ g (n+1) = g n) :
    ∃ i : T ≅ Z, ∀ n, q n ≫ i.hom = g n := by
  have sq n : ∃ u, u ≫ q (n+1) = q n := (step n).imp (fun _ => And.left)
  have feeds : Feeds R q := ⟨t,y,sq,fun l => generates sq (a l).epic⟩
  obtain ⟨p,hp⟩ := (o feeds z g step (fun n l => (kernels step
    ((a l).exact.range.symm.trans (b l).exact.range) n).le)).exists
  have : IsIso p := by
    refine glint_iso good t z p (fun l => (a l).iso ?_)
    unfold glint
    rw [ray_comp,ray_congr _ hp]
    exact b l
  exact ⟨asIso p,hp⟩

end

theorem Template.emerges (file : File Q R) (good : R.grid.Good)
    (disp : P.Display Q F) (c : P.DirectComplete) (d : Q.DirectComplete)
    {B : ℕ → C} {q : ∀ n, F.obj (B n) ⟶ T} (h : Template F R p q) : Emerges F q := by
  obtain ⟨_,_,v,lanes,e,r⟩ := h.lanes good disp.exact
  obtain ⟨k,hk,L,s,z,w,_,step⟩ := lanes.archive file disp c
  obtain ⟨i,hi⟩ := OneGrid.compare (oneGrid file d good) good (fun n => h.source (k n)) z h.target w
    (r k hk.tendsto_atTop) (fun n => ⟨F.map (v _ _ (hk (Nat.lt_succ_self n)).le),
      by rw [← F.map_comp,step],e ..⟩)
  refine ⟨L,i,fun n => v _ _ (hk.id_le n) ≫ s n,fun n => ?_⟩
  rw [F.map_comp,Category.assoc,hi,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

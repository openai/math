module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.MistOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Sees
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.CategoryTheory.Langlands.ExactChainBasic
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Vanishing errors and grid quotients

Use gauge of weight one on a fixed ultrafilter on ℕ. A family of arrows
induces rays at labels in mist. `Admits` tests the quotient rays; `Reads`
interprets a realizing quotient arrow there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open CategoryTheory.Langlands

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

abbrev haze := Gauge.one UFrame.omega

lemma bar_iff (a : ℕ → ℝ) (b : ℝ) :
    haze.bar a = haze.u.std b ↔ Tendsto a haze.f (𝓝 b) := by
  simpa only [haze, Gauge.one, one_mul] using haze.bar_tendsto a b

lemma bar_zero (a : ℕ → ℝ) :
    haze.bar a = 0 ↔ Tendsto a haze.f (𝓝 0) := bar_iff a 0

lemma bar_zero_of {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) :
    haze.bar a = 0 := (bar_zero _).mpr (h.mono_left UFrame.omega_le_atTop)

lemma bar_const_zero (a : ℝ) : haze.bar (fun _ => a) = 0 ↔ a = 0 := by
  rw [bar_zero]
  exact ⟨tendsto_nhds_unique tendsto_const_nhds, by rintro rfl; exact tendsto_const_nhds⟩

variable {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E] {s : Format}
variable [Serre.Available.{0}]

variable (F : AF C.ac E) {X Y Z : ℕ → C} {f : ∀ n, X n ⟶ Y n}

abbrev pool (E : Ac.{0}) [Abel E] [Measured E] := haze.space (fun _ => E)
abbrev run (X : ℕ → C) : pool E := haze.obj fun n => F.sample (X n)

def ray (f : ∀ n, X n ⟶ Y n) : Mor (run F X) (run F Y) :=
  haze.arrow (fun n => F.onTri (f n))

def stem {F G : AF C.ac E} (a : AT F G) (X : ℕ → C) : Mor (run F X) (run G X) :=
  haze.arrow (fun n => a.app (C.pack (X n)))

lemma ray_comp (f : ∀ n, X n ⟶ Y n) (g : ∀ n, Y n ⟶ Z n) :
    ray F f ≫ₐ ray F g = ray F (fun n => f n ≫ g n) := by
  simp only [ray, AF.onTri_comp, Gauge.arrow_seq]

lemma ray_congr {g : ∀ n, X n ⟶ Y n} (h : ∀ n, f n = g n) :
    ray F f = ray F g :=
  congrArg (ray F) (funext h)

lemma stem_ray {F G : AF C.ac E} (a : AT F G) (f : ∀ n, X n ⟶ Y n) :
    stem a X ≫ₐ ray G f = ray F f ≫ₐ stem a Y := by
  unfold stem ray
  rw [← Gauge.arrow_seq,← Gauge.arrow_seq]
  exact haze.arrow_congr (fun n => (a.natural (C.packMor (f n))).symm)

lemma ray_id (X : ℕ → C) : ray F (fun n => 𝟙 (X n)) = aid _ :=
  (haze.arrow_congr (fun n => F.map_aid (C.pack (X n)))).trans (haze.arrow_aid _)

variable (E) in
def dew : AF E (pool E) where
  obj x := haze.obj fun _ => x
  map f := haze.arrow fun _ => f
  map_aid _ := haze.arrow_aid _
  map_seq _ _ := haze.arrow_seq _ _
  map_add _ _ := haze.arrow_add _ _

lemma dew_exact (E : Ac.{0}) [Abel E] [Measured E] : (dew E).Exact :=
  AF.exact_iff.mpr fun _ _ _ _ _ h => haze.arrow_exact fun _ => h

lemma dew_faithful (E : Ac.{0}) [Abel E] [Measured E] : (dew E).Faithful := by
  apply (dew_exact E).faithful_iff.mpr
  intro x h
  exact (len_faithful E).eq_zero.mp ((bar_const_zero _).mp (haze.isZero_obj.mp h))

lemma dew_sub {x : E} (s : Sb x) : (dew E).sub s = haze.sub (fun _ => s) := by
  change (haze.arrow (fun _ => s.incl)).range = _
  rw [← Gauge.sub_range, Sb.range_incl]

lemma ray_epic {T : C} {q : ∀ n, X n ⟶ T} (h : Generates F q)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    (ray F (fun i => q (k i))).Epic := by
  apply (haze.arrow_epic _).mpr
  apply bar_zero_of
  refine (h.comp hk).congr' (.of_forall fun i => ?_)
  exact (sub_eq_iff_eq_add'.mpr ((len E).sb_add_quot _).symm)

omit [Serre.Available.{0}] in
lemma Generates.comp {T : C} {q : ∀ n, X n ⟶ T} {F : AF C.ac E}
    (h : Generates F q) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Generates F (fun i => q (k i)) :=
  Tendsto.comp (f := k) h hk

section

omit [Serre.Available.{0}]

variable {A : Ac.{0}} [Abel A]

/-- Abstract right-exact pair. -/
structure Right {x y z : A} (f : Mor x y) (p : Mor y z) : Prop where
  exact : ExactA f p
  epic : p.Epic

lemma Right.seq {x y z w : A} {f : Mor x y} {p : Mor y z} (h : Right f p)
    {g : Mor z w} (e : g.IsIso) : Right f (p ≫ₐ g) where
  exact := (ExactA.seq_mono e.monic).mpr h.exact
  epic := h.epic.seq e.epic

/-- A vertical arrow induces an isomorphism between two cokernels. -/
def Same {x y x' y' : A} (f : Mor x y) (f' : Mor x' y') (u : Mor y y') : Prop :=
  u.pull f'.range = f.range ∧ u.range ⊔ f'.range = ⊤

variable {x y z x' y' z' : A} {f : Mor x y} {f' : Mor x' y'} {u : Mor y y'}
  {p : Mor y z} {p' : Mor y' z'}

lemma Right.iso {v : Mor z z'} (a : Right f p) (b : Right f (p ≫ₐ v)) : v.IsIso := by
  refine Mor.Monic.isIso ?_ (.of_seq b.epic)
  rw [Mor.monic_iff_ker]
  apply a.epic.pull_injective
  rw [← Mor.ker_seq, Mor.pull_bot, ← a.exact.range, ← b.exact.range]

lemma Right.same_iff (a : Right f' p') : Same f f' u ↔ Right f (u ≫ₐ p') := by
  have e : u.range ⊔ f'.range = ⊤ ↔ (u ≫ₐ p').Epic := by
    rw [Mor.epic_iff_range, ← a.epic.pull_injective.eq_iff (a := (u ≫ₐ p').range),
      Mor.range_seq, Mor.pull_push, Mor.pull_top, a.exact.range]
  unfold Same
  rw [e, a.exact.range, ← Mor.ker_seq, eq_comm, ← ExactA.iff_range]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun b => ⟨b.exact,b.epic⟩⟩

lemma Same.iso (h : Same f f' u) (a : Right f p) (b : Right f' p')
    {v : Mor z z'} (e : p ≫ₐ v = u ≫ₐ p') : v.IsIso :=
  a.iso (e.symm ▸ b.same_iff.mp h)

end

variable (R : Screen s C E)

abbrev glint (f : ∀ n, X n ⟶ Y n) (i) := ray (R.view i) f

def Admits (f : ∀ n, X n ⟶ Y n) : Prop :=
  ∀ t, ExactMod (fun k => stem (R.edge t k) Y)
    (fun k => (glint R f (s.atTerm t k)).range)

def Reads (f : ∀ n, X n ⟶ Y n) (q : ∀ n, Y n ⟶ Z n) : Prop :=
  ∀ i, Right (glint R f i) (glint R q i)

lemma Reads.admits {R : Screen s C E} {q : ∀ n, Y n ⟶ Z n} (h : Reads R f q)
    (hz : ∀ t, ExactChain (fun k => stem (R.edge t k) Z)) : Admits R f :=
  fun t => (ExactMod.quotient_iff (fun k => glint R q (s.atTerm t k))
    (fun _ => (h _).epic) (fun _ => (h _).exact.range.symm)
    (fun _ => stem_ray ..)).mpr (hz t)

lemma const_chain (h : R.grid.Good) {T : C} (p : R.Pos T) (t : s.Test) :
    ExactChain (fun k => stem (R.edge t k) (fun _ => T)) :=
  (h.tests p t).map (dew_exact E)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

/-!
# Quotients by phase cut, as read through haze

A `File` supplies a notion of warmed-up (positive in fog) sequence.
It reads componentwise cuts when grid tests admit, and characterizes
vanishing arrow cost in terms of warmth and ray isomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}

section

variable {X Y Z X' Y' Z' : C}

variable (P) in
def QuotientCut (f : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∃ A H, ∃ g : Y ⟶ A, ∃ h : H ⟶ A, ∃ k : A ⟶ Z,
    C.tri f g ∧ C.tri h k ∧ P.High (1/2) H ∧ P.Low (1/2) Z ∧ g ≫ k = p

lemma quotientCut (P : Price C) (f : X ⟶ Y) : ∃ Z, ∃ p : Y ⟶ Z, QuotientCut P f p := by
  obtain ⟨A,g,t⟩ := C.cone f
  obtain ⟨H,Z,a,b,h,k,u⟩ := P.exists_cut (1/2) A
  exact ⟨_,_,_,_,_,_,_,t,u,a,b,rfl⟩

variable {f : X ⟶ Y} {p : Y ⟶ Z}

lemma QuotientCut.map (c : QuotientCut P f p) (d : P.Display Q F) :
    QuotientCut Q (F.map f) (F.map p) := by
  obtain ⟨_,_,_,_,_,t,u,a,b,rfl⟩ := c
  exact ⟨_,_,_,_,_,d.exact t,d.exact u,d.high a,d.low b,(F.map_comp ..).symm⟩

lemma QuotientCut.comp (c : QuotientCut P f p) : f ≫ p = 0 := by
  obtain ⟨_,_,_,_,_,t,_,_,_,rfl⟩ := c
  rw [← Category.assoc,t.comp,zero_comp]

lemma QuotientCut.low (c : QuotientCut P f p) : P.Low (1/2) Z := by
  obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := c
  exact b

lemma QuotientCut.high (c : QuotientCut P f p) {x} (hx : P.High x X) (hy : P.High x Y) :
    P.High x Z := by
  obtain ⟨A,H,_,_,_,t,u,a,b,_⟩ := c
  have cut : P.IsCut _ H A Z := ⟨a,b,u.ext⟩
  exact cut.high_B (P.high_right t.ext hy hx (by linarith))

lemma QuotientCut.lift (c : QuotientCut P f p) {f' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
    (c' : QuotientCut P f' p') {u : X ⟶ X'} {v : Y ⟶ Y'} (e : f ≫ v = u ≫ f') :
    ∃ w, p ≫ w = v ≫ p' := by
  obtain ⟨_,_,_,_,_,t,s,a,_,rfl⟩ := c
  have z : f ≫ v ≫ p' = 0 := by
    rw [← Category.assoc,e,Category.assoc,c'.comp,comp_zero]
  obtain ⟨i,hi⟩ := t.desc z
  obtain ⟨w,hw⟩ := P.desc s a c'.low i
  exact ⟨w, by rw [Category.assoc,hw,hi]⟩

end

variable {s : Format} {E : Ac.{0}} [Abel E] [Measured E] [Serre.Available.{0}]

structure File (P : Price C) (R : Screen s C E) where
  Warm : (ℕ → C) → Prop
  high {X : C} : R.Pos X → P.High (-5/100) X
  cool {X} : Warm (fun _ => X) → R.Pos X
  read {X Y Z : ℕ → C} (f : ∀ i, X i ⟶ Y i) (p : ∀ i, Y i ⟶ Z i) :
    (∀ i, R.Pos (X i)) → (∀ i, R.Pos (Y i)) →
    (∀ i, QuotientCut P (f i) (p i)) → Admits R f →
    Warm Z ∧ Reads R f p
  cost {X Y : ℕ → C} (f : ∀ i, X i ⟶ Y i) :
    Warm X → P.Bounded Y →
    (haze.bar (fun i => P.cost (f i)) = 0 ↔ Warm Y ∧ ∀ l, (glint R f l).IsIso)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

/-!
# Filing sequential presentations

Given pointwise-positive lanes of arrows with connecting squares,
assume in haze (along any reindexings):

* Quotient admitted.
* Connections induce iso on cokernels.

With filing and direct completeness we can realize the quotient by
one actual positive object. This works relative to a display.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

lemma select_tail (d : ∀ n m : ℕ, n ≤ m → ℝ)
    (nonneg : ∀ n m h, 0 ≤ d n m h)
    (vanish : ∀ (n m : ℕ → ℕ) (h : ∀ i, n i ≤ m i), Tendsto n atTop atTop →
      haze.bar (fun i => d _ _ (h i)) = 0) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k, Summable (fun i => d _ _ (hk (Nat.lt_succ_self i)).le) := by
  have bound (ε : ℝ) (hε : 0 < ε) : ∃ i, ∀ n ≥ i, ∀ m h, d n m h ≤ ε := by
    by_contra! bad
    choose n a m h r using bad
    have w := (bar_zero _).mp (vanish n m h (tendsto_atTop_mono a tendsto_id))
    obtain ⟨i,hi⟩ := (w.eventually (gt_mem_nhds hε)).exists
    exact (r i).not_ge hi.le
  choose b hb using fun i : ℕ => bound ((1/2)^i) (by positivity)
  let k : ℕ → ℕ := Nat.rec (b 0) (fun i x => max (b (i+1)) (x+1))
  have hk : StrictMono k := strictMono_nat_of_lt_succ (fun i => le_max_right (b (i+1)) (k i + 1))
  have hb' (i) : b i ≤ k i := by
    cases i
    · exact le_refl _
    · exact le_max_left _ _
  refine ⟨k,hk,Summable.of_nonneg_of_le (fun _ => nonneg ..) (fun i => hb i _ (hb' i) _ _)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
variable {s : Format} {E : Ac.{0}} [Abel E] [Measured E] {R : Screen s D E}
variable [Serre.Available.{0}]

variable {X Y Z : ℕ → C}

abbrev Links (Y : ℕ → C) := ∀ n m, n ≤ m → (Y n ⟶ Y m)

structure Lanes (R : Screen s D E) (F : C ⥤ D) (f : ∀ n, X n ⟶ Y n) (v : Links Y) : Prop where
  source n : R.Pos (F.obj (X n))
  target n : R.Pos (F.obj (Y n))
  square n m (h : n ≤ m) : ∃ u, f n ≫ v n m h = u ≫ f m
  admits {k : ℕ → ℕ} : Tendsto k atTop atTop → Admits R (fun i => F.map (f (k i)))
  same {n m : ℕ → ℕ} (h : ∀ i, n i ≤ m i) :
    Tendsto n atTop atTop → ∀ l,
    Same (glint R (fun i => F.map (f (n i))) l) (glint R (fun i => F.map (f (m i))) l)
      (glint R (fun i => F.map (v _ _ (h i))) l)

theorem Lanes.archive {f : ∀ n, X n ⟶ Y n} {v : Links Y} (h : Lanes R F f v)
    (file : File Q R) (disp : P.Display Q F) (direct : P.DirectComplete) :
    ∃ (k : ℕ → ℕ) (hk : StrictMono k) (L : C) (s : ∀ i, Y (k i) ⟶ L),
      R.Pos (F.obj L) ∧ Reads R (fun i => F.map (f (k i))) (fun i => F.map (s i)) ∧
      (∀ i, f (k i) ≫ s i = 0) ∧
      (∀ i, v _ _ (hk (Nat.lt_succ_self i)).le ≫ s (i+1) = s i) := by
  choose Z p cut using fun n => quotientCut P (f n)
  have band n : P.Ioc (-5/100) (1/2) (Z n) :=
    ⟨disp.high_iff.mp (((cut n).map disp).high
      (file.high (h.source n)) (file.high (h.target n))), (cut n).low⟩
  choose w hw using fun n m l => (cut n).lift (cut m) (h.square n m l).choose_spec
  have read (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) := file.read _ _
    (fun i => h.source (k i)) (fun i => h.target (k i)) (fun i => (cut (k i)).map disp)
    (h.admits hk)
  have vanish (n m : ℕ → ℕ) (r : ∀ i, n i ≤ m i) (hn : Tendsto n atTop atTop) :
      haze.bar (fun i => P.cost (w _ _ (r i))) = 0 := by
    obtain ⟨a,b⟩ := read n hn
    obtain ⟨c,d⟩ := read m (tendsto_atTop_mono r hn)
    simp_rw [← disp.cost]
    refine (file.cost _ a ⟨_,_,fun i => ⟨disp.high (band (m i)).1,disp.low (band (m i)).2⟩⟩).mpr
      ⟨c,fun l => (h.same r hn l).iso (b l) (d l) ?_⟩
    unfold glint
    rw [ray_comp,ray_comp]
    exact ray_congr _ (fun i => by rw [← F.map_comp,hw,F.map_comp])
  obtain ⟨k,hk,sum⟩ := select_tail _ (fun _ _ _ => P.cost_nonneg _) vanish
  obtain ⟨L,t,step,conv⟩ := direct ⟨⟨_,_,fun i => band (k i)⟩,sum⟩
  obtain ⟨a,b⟩ := read k hk.tendsto_atTop
  obtain ⟨c,d⟩ := (file.cost (fun i => F.map (t i)) a (Q.bounded_const _)).mp
    (by simp_rw [disp.cost]; exact bar_zero_of conv)
  refine ⟨k,hk,L,fun i => p (k i) ≫ t i,file.cool c,?_,?_,?_⟩
  · intro l
    unfold glint
    simp_rw [F.map_comp]
    rw [← ray_comp]
    exact (b l).seq (d l)
  · intro i
    rw [← Category.assoc,(cut _).comp,zero_comp]
  · intro i
    rw [← Category.assoc,← hw,Category.assoc,step]

lemma sub_cauchy {x : E} {s : ℕ → Sb x} (a : Monotone s)
    {n m : ℕ → ℕ} (h : ∀ i, n i ≤ m i) (hn : Tendsto n atTop atTop) :
    haze.sub (fun i => s (n i)) = haze.sub (fun i => s (m i)) := by
  have p := tendsto_atTop_ciSup ((len E).sb_mono.comp a)
    ⟨_,Set.forall_mem_range.mpr fun i => (len E).sb_le (s i)⟩
  have t := (p.comp (tendsto_atTop_mono h hn)).sub (p.comp hn)
  rw [sub_self] at t
  refine (haze.sub_eq _ _).mpr (bar_zero_of (t.congr' (.of_forall fun i => ?_)))
  change _ = (len E).sbDist (s (n i)) (s (m i))
  rw [Length.sbDist,sup_eq_right.mpr (a (h i)),inf_eq_left.mpr (a (h i))]
  rfl

theorem archive_fixed (file : File Q R) (direct : Q.DirectComplete)
    {S : ℕ → D} {T : D} (f : ∀ n, S n ⟶ T)
    (source : ∀ n, R.Pos (S n)) (target : R.Pos T)
    (step : ∀ n, ∃ u, u ≫ f (n+1) = f n)
    (admits : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → Admits R (fun i => f (k i))) :
    ∃ (L : D) (q : T ⟶ L), R.Pos L ∧ (∀ n, f n ≫ q = 0) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ Reads R (fun i => f (k i)) (fun _ => q) := by
  have go n m (h : n ≤ m) : ∃ u, u ≫ f m = f n := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨_, Category.id_comp _⟩
    | succ m _ ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := step m
      exact ⟨u ≫ v,by rw [Category.assoc,hv,hu]⟩
  have lanes : Lanes R (𝟭 D) f (fun _ _ _ => 𝟙 T) := by
    refine ⟨source,fun _ => target,?_,fun hk => admits _ hk,?_⟩
    · intro n m h
      obtain ⟨u,e⟩ := go n m h
      exact ⟨u,by rw [Category.comp_id,e]⟩
    · intro n m h hn l
      change Same (ray (R.view l) (fun i => f (n i))) (ray (R.view l) (fun i => f (m i)))
        (ray (R.view l) (fun _ => 𝟙 T))
      rw [ray_id _ (fun _ => T)]
      constructor
      · rw [Mor.aid_pull]
        unfold ray
        rw [← Gauge.sub_range, ← Gauge.sub_range]
        refine (sub_cauchy (s := fun a => ((R.view l).onTri (f a)).range) ?_ h hn).symm
        intro a b e
        obtain ⟨u,r⟩ := go a b e
        dsimp only
        rw [← r,AF.onTri_comp]
        exact Mor.range_seq_le ..
      · simp
  obtain ⟨k,hk,L,s,pos,read,z,d⟩ := lanes.archive file (.refl _) direct
  have eq : s = fun _ => s 0 := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (Category.id_comp _).symm.trans ((d i).trans ih)
  rw [eq] at z read
  refine ⟨L,s 0,pos,?_,k,hk,read⟩
  intro n
  obtain ⟨u,e⟩ := go n (k n) (hk.id_le n)
  rw [← e,Category.assoc,z,comp_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

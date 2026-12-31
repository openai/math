module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft.Archive
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.WelcomeAPI
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Receiving spans

A positive object receives arrows from positives. If their ranges span
a test-exact subobject on the grid, file the quotient presentation.
Use length completeness to approximate the span by a growing sequence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

lemma monotone_extract {A X : Type} [Nonempty A] [Preorder A] [IsDirectedOrder A]
    [PseudoMetricSpace X] {f : A → X} {x} (h : Tendsto f atTop (𝓝 x)) :
    ∃ k : ℕ → A, Monotone k ∧ Tendsto (fun n => f (k n)) atTop (𝓝 x) := by
  choose a ha using fun i : ℕ =>
    eventually_atTop.1 (Metric.tendsto_nhds.1 h (1/((i:ℝ)+1)) (by positivity))
  choose u hu using fun a b : A => exists_ge_ge a b
  let k : ℕ → A := Nat.rec (a 0) (fun i z => u z (a (i+1)))
  have ge i : a i ≤ k i := by
    cases i with
    | zero => exact le_refl _
    | succ i => exact (hu (k i) _).2
  exact ⟨k,monotone_nat_of_le_succ (fun i => (hu (k i) _).1),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (ha i _ (ge i)).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

variable {D : TriCat.{0}} {s : Format} {E : Ac.{0}} [Abel E]
  {R : Screen s D E} {Y : D.ac}

structure Note (W : ∀ l, Sb (R.grid.eval l Y)) where
  obj : D.ac
  hom : Mor obj Y
  pos : R.grid.Pos obj
  le l : ((R.grid.eval l).map hom).range ≤ W l

variable {W : ∀ l, Sb (R.grid.eval l Y)}

instance : Preorder (Note (R := R) W) where
  le a b := ∃ u, u ≫ₐ b.hom = a.hom
  le_refl _ := ⟨_,Mor.aid_seq _⟩
  le_trans _ _ _ := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u ≫ₐ v,by rw [Mor.seq_assoc,hv,hu]⟩

lemma note_directed (good : R.grid.Good) :
    Nonempty (Note (R := R) W) ∧ IsDirectedOrder (Note (R := R) W) := by
  refine ⟨⟨0,0,good.zero,by simp⟩, ⟨fun a b => ?_⟩⟩
  have pos : R.grid.Pos (bip a.obj b.obj) :=
    good.ext a.pos b.pos (D.biprod_tri ..).ext
  refine ⟨⟨_,bip.desc a.hom b.hom,pos,?_⟩,⟨_,bip.inl_desc ..⟩,⟨_,bip.inr_desc ..⟩⟩
  intro l
  rw [← ((R.grid.eval l).bipIso _ _).inv_epic.range_seq, AF.bipIso_desc,bip.range_desc]
  exact sup_le (a.le l) (b.le l)

variable [Measured E] [LengthComplete E]

open scoped RankMetric in
lemma notes (good : R.grid.Good) (labels : Finite s.Label)
    {α : Type} {A : α → D.ac} (f : ∀ i, Mor (A i) Y)
    (a : ∀ i, R.grid.Pos (A i))
    (span : ∀ l, IsLUB (Set.range fun i => ((R.grid.eval l).map (f i)).range) (W l)) :
    ∃ k : ℕ → Note (R := R) W, Monotone k ∧
      Tendsto (fun n l => ((R.grid.eval l).map (k n).hom).range) atTop (𝓝 W) := by
  let := Fintype.ofFinite s.Label
  obtain ⟨_,_⟩ := note_directed (W := W) good
  let g (b : Note (R := R) W) (l) := ((R.grid.eval l).map b.hom).range
  refine monotone_extract (f := g) (tendsto_pi_nhds.mpr (fun l => ?_))
  have m : Monotone (fun b => g b l) := by
    rintro b c ⟨_,e⟩
    dsimp only [g]
    rw [← e,AF.map_seq]
    exact Mor.range_seq_le ..
  have sup : ⨆ b, g b l = W l := by
    apply le_antisymm
    · exact iSup_le fun b => b.le l
    · refine (span l).2 ?_
      rintro _ ⟨i,rfl⟩
      exact le_iSup (fun b => g b l) ⟨_,_,a i, fun j => (span j).1 ⟨i,rfl⟩⟩
  exact sup ▸ tendsto_atTop_iSup m

theorem welcomes [Serre.Available.{0}] {Q : Price D} (file : File Q R) (good : R.grid.Good)
    (labels : Finite s.Label) (direct : Q.DirectComplete) : R.grid.Welcomes := by
  intro Y α A f W y a span tests
  obtain ⟨k,mono,tend⟩ := notes good labels f a span
  let g n := (k n).hom.untri
  have step n : ∃ u, u ≫ g (n+1) = g n := by
    obtain ⟨u,h⟩ := mono (Nat.le_succ n)
    exact ⟨u.untri,h⟩
  have range (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) (l) :
      (glint R (fun n => g (p n)) l).range = (dew E).sub (W l) := by
    unfold glint ray
    rw [← Gauge.sub_range,dew_sub]
    refine (haze.sub_eq (fun i => ((R.grid.eval l).map (k (p i)).hom).range) (fun _ => W l)).mpr ?_
    simp_rw [← Sb.dist_eq]
    exact bar_zero_of (tendsto_iff_dist_tendsto_zero.mp ((tendsto_pi_nhds.mp tend l).comp hp))
  have admits p (hp : Tendsto p atTop atTop) : Admits R (fun n => g (p n)) := by
    intro t
    simp_rw [range p hp]
    exact (((good.tests y t).exactOn_iff _).mp (tests t)).map (dew_exact E)
  obtain ⟨L,q,pos,_,p,hp,r⟩ := archive_fixed file direct g (fun n => (k n).pos) y step admits
  let z : Mor Y (D.pack L) := q
  have epi : R.grid.Epi z :=
    ⟨y,pos,fun l => (dew_faithful E).of_map_epic (r l).epic⟩
  obtain ⟨X,m,t,mono⟩ := good.kernel epi
  refine ⟨_,m,mono,fun l => ?_⟩
  rw [(good.short t mono.source epi.target l).exact.range]
  apply (dew_faithful E).sub_injective
  rw [(dew_exact E).sub_ker]
  exact (r l).exact.range.symm.trans (range p hp.tendsto_atTop l)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

/-!
# One-grid principle

Construct a quotient of Z⊕T by an increasing family of graphs.
In haze this subobject passes tests since identified with T,
and the quotient is identified with Z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open CategoryTheory.Langlands

open _root_.CategoryTheory Limits Filter Topology
open scoped Ac

section

variable {A : Ac.{0}} [Abel A]

structure ProjectsOnto {x y t : A} (f : Mor x y) (p : Mor y t) : Prop where
  onto : (f ≫ₐ p).Epic
  ker : (f ≫ₐ p).ker ≤ f.ker

lemma ProjectsOnto.iso {x y z t w : A} {f : Mor x y} {p : Mor y t} (h : ProjectsOnto f p)
    {j : Mor z y} (s : ShortExactA j p) {q : Mor y w} (r : Right f q) :
    (j ≫ₐ q).IsIso := by
  rw [Mor.isIso_iff,Mor.monic_iff]
  constructor
  · intro a ha
    rw [Mor.seq_apply] at ha
    obtain ⟨b,hb⟩ := (r.exact _).mp ha
    have e : p (f b) = 0 := hb.symm ▸ s.exact.apply_eq_zero a
    exact Mor.monic_iff.mp s.monic _ (hb.symm.trans (h.ker (by rw [Mor.mem_ker,Mor.seq_apply,e])))
  · intro c
    obtain ⟨a,rfl⟩ := r.epic c
    obtain ⟨b,hb⟩ := h.onto (p a)
    rw [Mor.seq_apply] at hb
    obtain ⟨d,hd⟩ := (s.exact (a - f b)).mp (by simp [hb])
    exact ⟨d,by simp [hd,r.exact.apply_eq_zero]⟩

lemma projects_exactMod {X Y T : ℕ → A}
    (f : ∀ i, Mor (X i) (Y i)) (p : ∀ i, Mor (Y i) (T i)) (h : ∀ i, ProjectsOnto (f i) (p i))
    (u : ∀ i, Mor (X i) (X (i+1)))
    {v : ∀ i, Mor (Y i) (Y (i+1))} {w : ∀ i, Mor (T i) (T (i+1))}
    (a : ∀ i, u i ≫ₐ f (i+1) = f i ≫ₐ v i) (b : ∀ i, v i ≫ₐ p (i+1) = p i ≫ₐ w i)
    (d : ExactChain v) (e : ExactChain w) : ExactMod v (fun i => (f i).range) := by
  rw [← d.exactOn_iff]
  refine ⟨by rw [d.monic.ker,bot_inf_eq],fun i => Sb.ext fun z => ?_⟩
  constructor
  · rintro ⟨hz, x, rfl⟩
    rw [Mor.mem_ker] at hz
    obtain ⟨y,hy⟩ := (e.exact i (p (i+1) (f (i+1) x))).mp (by
      rw [← Mor.seq_apply,← b,Mor.seq_apply,hz]; simp)
    obtain ⟨t,ht⟩ := (h i).onto y
    have err : u i t - x ∈ (f (i+1) ≫ₐ p (i+1)).ker := by
      rw [Mor.mem_ker]
      simp only [Mor.map_sub,sub_eq_zero]
      rw [← Mor.seq_apply,← Mor.seq_assoc,a,Mor.seq_assoc,b,← Mor.seq_assoc,Mor.seq_apply,ht,
        hy,Mor.seq_apply]
    have r := (h _).ker err
    rw [Mor.mem_ker,Mor.map_sub,sub_eq_zero,← Mor.seq_apply,a,Mor.seq_apply] at r
    exact ⟨_,⟨t,rfl⟩,r⟩
  · rintro ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨(d.exact i).apply_eq_zero _,u i x, by rw [← Mor.seq_apply,a,Mor.seq_apply]⟩

end

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
variable {s : Format} {E : Ac.{0}} [Abel E] [Measured E] {R : Screen s D E}
variable [Serre.Available.{0}]

variable {S : ℕ → D} {T Y Z : D}

omit [Serre.Available.{0}] [Measured E] in
lemma ker_lift (F : AF D.ac E) (q : Y ⟶ T) (g : Y ⟶ Z)
    (h : (F.onTri q).ker ≤ (F.onTri g).ker) :
    (F.onTri q).ker ≤ (F.onTri (biprod.lift g q)).ker := by
  have e : biprod.lift g q = g ≫ biprod.inl + q ≫ biprod.inr := by
    ext <;> simp
  have add {a b : D} (r s : a ⟶ b) : F.onTri (r+s) = F.onTri r + F.onTri s :=
    F.map_add (D.packMor r) (D.packMor s)
  rw [e,add,F.onTri_comp,F.onTri_comp]
  intro x hx
  have hz := h hx
  rw [Mor.mem_ker] at hz hx ⊢
  simp [hz,hx]

lemma sub_mono {x : ℕ → E} {s t : ∀ n, Sb (x n)} (h : ∀ n, s n ≤ t n) :
    haze.sub s ≤ haze.sub t :=
  inf_eq_left.mp ((haze.sub_inf s t).symm.trans (congrArg _ (funext fun n => inf_eq_left.mpr (h n))))

lemma ray_ker_le (F : AF D.ac E) {X Y Z : ℕ → D} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, X i ⟶ Z i)
    (h : ∀ i, (F.onTri (f i)).ker ≤ (F.onTri (g i)).ker) :
    (ray F f).ker ≤ (ray F g).ker := by
  unfold ray
  rw [← Gauge.sub_ker,← Gauge.sub_ker]
  exact sub_mono h

lemma projects_admits (good : R.grid.Good) (y : R.Pos Y) (t : R.Pos T)
    (f : ∀ n, S n ⟶ Y) (p : Y ⟶ T)
    (h : ∀ l, ProjectsOnto (glint R f l) (glint R (fun _ => p) l)) : Admits R f :=
  fun k => projects_exactMod _ _ (fun _ => h _) (fun i => stem (R.edge k i) S)
    (fun _ => stem_ray ..) (fun _ => stem_ray ..) (const_chain R good y k)
    (const_chain R good t k)

lemma Feeds.ext {q : ∀ n, S n ⟶ T} (feeds : Feeds R q)
    (good : R.grid.Good) (z : R.Pos Z) (g g' : T ⟶ Z) (h : ∀ n, q n ≫ g = q n ≫ g') :
    g = g' := by
  refine good.hom_ext feeds.target z (f := D.packMor g) (f' := D.packMor g') (fun l => ?_)
  apply dew_faithful E
  change ray (R.view l) (fun _ => g) = ray (R.view l) (fun _ => g')
  exact (ray_epic _ (feeds.generates l) tendsto_id).cancel.mp (by
    rw [ray_comp,ray_comp]; exact ray_congr _ h)

/-- Reflection on arrows through rays. -/
lemma glint_iso (good : R.grid.Good) (y : R.Pos Y) (z : R.Pos Z)
    (f : Y ⟶ Z) (h : ∀ l, (glint R (fun _ => f) l).IsIso) : IsIso f :=
  ⟨good.conservative y z (f := D.packMor f) (fun l => (dew_faithful E).of_map_isIso (h l))⟩

theorem oneGrid (file : File Q R) (direct : Q.DirectComplete) (good : R.grid.Good) :
    OneGrid R := by
  intro S T q feeds Z z g step ker
  let f n := biprod.lift (g n) (q n)
  let p : Z ⊞ T ⟶ T := biprod.snd
  have projects (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (l) :
      ProjectsOnto (glint R (fun i => f (k i)) l) (glint R (fun _ => p) l) := by
    have e : glint R (fun i => f (k i)) l ≫ₐ glint R (fun _ => p) l =
        glint R (fun i => q (k i)) l :=
      (ray_comp ..).trans (ray_congr _ (fun i => biprod.lift_snd ..))
    constructor
    · rw [e]
      exact ray_epic _ (feeds.generates l) hk
    · rw [e]
      exact ray_ker_le _ _ _ (fun i => ker_lift _ _ _ (ker _ _))
  have y : R.Pos (Z ⊞ T) := good.ext z feeds.target (D.biprod_tri Z T).ext
  have step' n : ∃ u, u ≫ f (n+1) = f n := by
    obtain ⟨u,a,b⟩ := step n
    exact ⟨u,by ext <;> simp [f,a,b]⟩
  obtain ⟨L,r,pos,zero,k,hk,read⟩ := archive_fixed file direct f feeds.source y step'
    (fun k h => projects_admits good y feeds.target _ p (projects k h))
  let m := biprod.inl ≫ r
  have : IsIso m := by
    refine glint_iso good z pos m (fun l => ?_)
    have s := (dew_exact E)
      (good.short (f := D.packMor biprod.inl) (g := D.packMor p)
        (D.biprod_tri Z T) z feeds.target l)
    unfold glint m
    rw [← ray_comp]
    exact (projects k hk.tendsto_atTop l).iso s (read l)
  let a := -(biprod.inr ≫ r ≫ inv m)
  have aq n : q n ≫ a = g n := by
    rw [← cancel_mono m]
    have e : f n = g n ≫ biprod.inl + q n ≫ biprod.inr := by ext <;> simp [f]
    have b := zero n
    rw [e,Preadditive.add_comp,Category.assoc,Category.assoc] at b
    rw [Category.assoc]
    simpa [a] using (eq_neg_of_add_eq_zero_left b).symm
  exact ⟨a,aq,fun b hb => feeds.ext good z _ _ (fun n => (hb n).trans (aq n).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

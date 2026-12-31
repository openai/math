module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.AlgebraicGeometry.Langlands.Ban.LyricNorm
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # Norm of a vector on an affinoid family -/

@[expose] public section

noncomputable section
open Filter Topology CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lyric

open AlgebraicGeometry.Langlands

open AG Berk

variable {G : Ground} (F : FieldOver G)
  (A : Type) [NormedCommRing A] [NormedAlgebra F.K A]

abbrev bank : CommAlgCat.{0} G.k :=
  letI : Algebra G.k (Ban F.K A) := Algebra.compHom _ (algebraMap G.k F.K)
  CommAlgCat.of G.k (Ban F.K A)

abbrev cash : CommAlgCat.{0} G.k := CommAlgCat.of G.k F.K

def cut (z : A →ₐ[F.K] F.K) : bank F A ⟶ cash F :=
  letI : Algebra G.k (Ban F.K A) := Algebra.compHom _ (algebraMap G.k F.K)
  CommAlgCat.ofHom { (Ban.eval z).toRingHom with
    commutes' a := (Ban.eval z).commutes (algebraMap G.k F.K a) }

abbrev spend : F.ring ⟶ cash F := (F.valEnv zero_lt_one).ι

structure Bazaar (X : Space G.k) where
  trader : X (bank F A)
  client (z : A →ₐ[F.K] F.K) : X F.ring
  same z : X.map (cut F A z) trader = X.map (spend F) (client z)

variable {F A} {X : Space G.k} (p : Bazaar F A X)

def Calm : Prop := ∀ z z', X.map F.red (p.client z) = X.map F.red (p.client z')

def price (L : QC.Line X) (e : ∀ z, L.Frame (p.client z))
    (v : L.sheaf.obj p.trader) (z : A →ₐ[F.K] F.K) : ℝ :=
  ‖((e z).map (spend F) rfl).coeff (L.sheaf.map _ (p.same z) v)‖

variable {L : QC.Line X}

private def hit (s : L.sheaf.Sec) z :=
  s.eval (X.map F.red (p.client z)) ≠ 0

variable (e : ∀ z, L.Frame (p.client z))

private theorem num (s : L.sheaf.Sec) (z) :
    price p L e (s.eval p.trader) z ≤ 1 ∧
    (hit p s z → price p L e (s.eval p.trader) z = 1) := by
  unfold price
  rw [s.naturality, ← s.naturality (spend F) rfl, QC.Line.Frame.coeff_map]
  let a := (e z).coeff (s.eval (p.client z))
  refine ⟨a.2, fun h => a.2.eq_of_not_lt ?_⟩
  intro lt
  have ha : F.red a = 0 := F.residue_eq_zero.mpr lt
  apply h
  apply ((e z).map F.red rfl).coeff_injective
  rw [← s.naturality F.red rfl, QC.Line.Frame.coeff_map, QC.Line.Frame.coeff_zero]
  exact ha

variable (v : L.sheaf.obj p.trader)
  (d : L.sheaf.obj p.trader →ₗ[bank F A] bank F A)

private theorem price_ex (w : L.sheaf.obj p.trader) z :
    ‖Ban.eval z (d w)‖ * price p L e v z = ‖Ban.eval z (d v)‖ * price p L e w z := by
  have h := congrArg (fun v => ((e z).map (spend F) rfl).coeff
    (L.sheaf.mapL _ (p.same z) v)) (L.exchange d w v)
  dsimp only at h
  rw [map_smulₛₗ,map_smulₛₗ,QC.Line.Frame.coeff_smul,QC.Line.Frame.coeff_smul] at h
  simpa only [norm_mul] using! congrArg norm h

variable [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A]


attribute [local instance] Ban.lyric_cn

private theorem analyt {ι : Type*} [Finite ι] (x : Berk A) (q : (A →ₐ[F.K] F.K) → ℝ)
    {b : Ban F.K A} (hb : b ∉ Ban.lyricIdeal F.K x) (a : ι → Ban F.K A)
    {i} (ha : a i ∉ Ban.lyricIdeal F.K x) (pos : ∀ z, 0 ≤ q z)
    (le : ∀ j z, ‖Ban.eval z (a j)‖ * q z ≤ ‖Ban.eval z b‖)
    (eq : ∀ z, ∃ i, ‖Ban.eval z (a i)‖ * q z = ‖Ban.eval z b‖) :
    (∃ r > 0, Tendsto q (x.cn F.K) (𝓝 r)) ∧
      ((∃ i, ∀ z, ‖Ban.eval z (a i)‖ * q z = ‖Ban.eval z b‖) →
        HarmAt x (fun z => Real.log (q z))) := by
  obtain ⟨rb,pb,lb⟩ := Ban.lyric_pos hb
  obtain ⟨ri,pi,li⟩ := Ban.lyric_pos ha
  let := Fintype.ofFinite ι
  let : Nonempty ι := ⟨i⟩
  let m := Finset.univ.sup' Finset.univ_nonempty (fun j z => ‖Ban.eval z (a j)‖)
  choose ra la using fun j => Ban.lyric_limit x (a j)
  let rm := Finset.univ.sup' Finset.univ_nonempty ra
  have lm : Tendsto m (x.cn F.K) (𝓝 rm) :=
    .finset_sup'_nhds _ (fun j _ => la j)

  have pm : 0 < rm := pi.trans_le (by
    rw [tendsto_nhds_unique li (la i)]
    exact Finset.le_sup' ra (Finset.mem_univ i))
  have mq z : m z * q z = ‖Ban.eval z b‖ := by
    rw [show m z = Finset.univ.sup' Finset.univ_nonempty
      (fun j => ‖Ban.eval z (a j)‖) by simp [m]]
    obtain ⟨j,eq⟩ := eq z
    refine le_antisymm ?_ (eq ▸ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun j => ‖Ban.eval z (a j)‖) (Finset.mem_univ j)) (pos z))
    obtain ⟨k,-,hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => ‖Ban.eval z (a j)‖)
    rw [hk]
    exact le k z
  have lq : Tendsto q (x.cn F.K) (𝓝 (rb/rm)) :=
    (lb.div lm pm.ne').congr' (by
      filter_upwards [lm.eventually (lt_mem_nhds pm)] with z hz
      exact (div_eq_iff hz.ne').mpr ((mq z).symm.trans (mul_comm ..)))
  have pq := div_pos pb pm
  refine ⟨⟨_,pq,lq⟩,?_⟩
  rintro ⟨j,hj⟩
  have eq := tendsto_nhds_unique_of_eventuallyEq ((la j).mul lq) lb (.of_forall hj)
  have pj : 0 < ra j := pos_of_mul_pos_left (eq.symm ▸ pb) pq.le
  have Bj := (Ban.lyric_nonzero x _ (fun h => pj.ne' (tendsto_nhds_unique (la j) h))).2
  have Bb := (Ban.lyric_nonzero x _ (fun h => pb.ne' (tendsto_nhds_unique lb h))).2
  apply (Bb.sub Bj).congr
  filter_upwards [lq.eventually (lt_mem_nhds pq), (la j).eventually (lt_mem_nhds pj)]
    with z hq hp
  rw [← hj z, Real.log_mul hp.ne' hq.ne', add_sub_cancel_left]

theorem earns {ι : Type*} [Finite ι] {s : ι → L.sheaf.Sec} (h : QC.Generates s)
    (x : Berk A) (hd : d v ∉ Ban.lyricIdeal F.K x) :
    (∃ a > 0, Tendsto (price p L e v) (x.cn F.K) (𝓝 a)) ∧
      (Calm p → HarmAt x (fun z => Real.log (price p L e v z))) := by
  let w := fun i => (s i).eval p.trader
  obtain ⟨i,hi⟩ : ∃ i, d (w i) ∉ Ban.lyricIdeal F.K x := by
    by_contra! hh
    apply hd
    clear hd
    induction v using h.induction with
    | mem i => exact hh i
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
    | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  have ex z : ∃ i, hit p (s i) z := by
    let y := X.map F.red (p.client z)
    let f : L.Frame y := (e z).map F.red rfl
    by_contra! hh
    simp only [hit,not_not] at hh
    have : f.vec = 0 := by
      generalize f.vec = a
      induction a using h.induction with
      | mem i => exact hh i
      | zero => rfl
      | add a b ha hb => rw [ha,hb,add_zero]
      | smul r a ha => rw [ha,smul_zero]
    exact one_ne_zero (f.coeff_vec.symm.trans (by rw [this,f.coeff_zero]))
  have eq (i) z (hz : hit p (s i) z) :
      ‖Ban.eval z (d (w i))‖ * price p L e v z = ‖Ban.eval z (d v)‖ := by
    unfold w
    rw [price_ex, (num p e _ z).2 hz, mul_one]
  obtain ⟨u,u'⟩ := analyt x (price p L e v) hd (fun i => d (w i)) hi
    (fun _ => norm_nonneg _) (by
      intro j z
      rw [price_ex]
      exact mul_le_of_le_one_right (norm_nonneg _) (num p e (s j) z).1)
    (fun z => (ex z).imp fun _ => eq _ z)
  refine ⟨u,fun hc => u' ?_⟩
  obtain ⟨z,-⟩ := (eventually_true (f := x.cn F.K)).exists
  obtain ⟨i,hi⟩ := ex z
  exact ⟨i,fun y => eq _ y (by unfold hit; rw [hc y z]; exact hi)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lyric

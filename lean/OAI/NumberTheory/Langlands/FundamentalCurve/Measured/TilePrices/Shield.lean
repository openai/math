module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Defect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Star

/-!
# Column support in the sequence lattice
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

open Forms Sites
open Trop (pair)

variable {I : Type} {l : Filter I}

/-- A sequence is supported by base terms. -/
def Shield (f : B ⟶ A.F s) (x : T.Space s l) : Prop :=
  ∃ a, |x| ≤ T.relay l f a

variable {f : B ⟶ A.F s}

namespace Shield
variable {T} {x y : T.Space s l}

lemma mono (hx : T.Shield f x) (h : |y| ≤ |x|) : T.Shield f y :=
  let ⟨_,hx⟩ := hx; ⟨_,h.trans hx⟩

lemma zero : T.Shield f (0 : T.Space s l) := ⟨0,by simp⟩

lemma base (a) : T.Shield f (T.relay l f a) := ⟨|a|, by rw [relay_abs]⟩

lemma add (hx : T.Shield f x) (hy : T.Shield f y) : T.Shield f (x+y) :=
  let ⟨a,hx⟩ := hx
  let ⟨b,hy⟩ := hy
  ⟨a+b,by rw [map_add]; exact (abs_add_le ..).trans (add_le_add hx hy)⟩

lemma scaled (hx : T.Shield f x) {n : ℕ} (h : |y| ≤ n • |x|) : T.Shield f y :=
  let ⟨a,hx⟩ := hx
  ⟨n • a,by rw [map_nsmul]; exact h.trans (nsmul_le_nsmul_right hx n)⟩

lemma glue (d : Split s t u)
    (ht : T.Shield (f ≫ A.res d.left) (T.cut d.left x))
    (hu : T.Shield (f ≫ A.res d.right) (T.cut d.right x)) :
    T.Shield f x :=
  let ⟨a,ht⟩ := ht
  let ⟨b,hu⟩ := hu
  ⟨a ⊔ b, T.glue_le d
    (by rw [cut_abs,cut_relay]; exact ht.trans (T.relay_mono _ le_sup_left))
    (by rw [cut_abs,cut_relay]; exact hu.trans (T.relay_mono _ le_sup_right))⟩

end Shield

local notation "tail" => (atTop : Filter ℕ)

lemma support_of_δ {x} (h : ∀ n, T.δ f (x n) ≤ 0) :
    ∃ a, T.stamp s tail x ≤ T.relay tail f a := by
  obtain ⟨_,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a ha using fun n => T.δ_small ((h n).trans_lt (hp n))
  exact ⟨a,(T.stamp_le _ _).mpr (squeeze_zero
    (fun _ => (T.val s).nonneg le_sup_right) (fun n => (ha n).le) ht)⟩

lemma stamp_nil (y : Trop k (A.F s)) (hy : 0 ≤ y)
    {ε : I → ℚ} (hp : 0 ≤ ε) (ht : Tendsto (fun i => (ε i : ℝ)) l (𝓝 0)) :
    T.stamp s l (fun i => ε i • y) = 0 := by
  have h := ht.mul_const (T.val s y)
  rw [zero_mul] at h
  refine T.stamp_zero.mpr (h.congr (fun i => ?_))
  rw [abs_of_nonneg (smul_nonneg (hp _) hy),map_smul,Rat.smul_def]

variable {d : Deco C} {g : C ⟶ A.F s}

lemma estimate (hg : Wide d g) {i : B ⟶ C} {x} (hx : d.DOk x)
    {E} (he : d.Estimate (i ≫ d.mer) x E) :
    ∃ a, |T.dread hg (d.dsym x)| ≤
      T.relay tail (i ≫ g) a + T.relay tail hg.mer (fun _ => E) := by
  obtain ⟨H,hH,ε,hp,ht,h⟩ := he
  choose a ha using h
  let b n := Trop.map (i ≫ d.mer).hom (a n)
  let e n := ε n • H
  have h : |x| ≤ b + e + (fun _ => E) := ha
  have hz : T.relay tail hg.mer e = 0 := by
    have hm : 0 ≤ Trop.map hg.mer.hom H := (map_zero _).ge.trans (Trop.map_mono _ hH)
    change T.stamp _ _ (fun n => Trop.map _ (ε n • H)) = _
    simp only [map_smul]
    exact T.stamp_nil _ hm hp ht
  have hl := T.relay_mono (l := tail) hg.mer h
  rw [relay_abs,map_add,map_add,hz,add_zero] at hl
  have eq := T.relay_comp (l := tail) (i ≫ d.mer) hg.mer a
  rw [Category.assoc,hg.mer_mer] at eq
  exact ⟨a,by rw [T.dread_dsym hg hx,eq]; exact hl⟩

lemma bound (hg : Wide d g) {i : B ⟶ C} {x} (hx : x ∈ d.bounded (i ≫ d.mer)) :
    T.Shield (i ≫ g) (T.dread hg x) := by
  obtain ⟨_,hx,he,rfl⟩ := hx
  simpa [Shield,show (fun _ => 0) = (0 : d.DSeq) from rfl] using T.estimate hg hx he

lemma bound_self (hg : Wide d g) {x} (hx : x ∈ d.bounded d.mer) :
    T.Shield g (T.dread hg x) :=
  T.bound hg (i := 𝟙 C) hx

lemma bound_pb (hg : Wide d g) {i : B ⟶ C} {a} (hi : IsPrincipal i.op a)
    (sq : i ≫ g = f)
    {x} (hx : x ∈ d.bounded (d.inc ≫ d.mer)) :
    T.Shield f (T.dread hg x) := by
  obtain ⟨b,h⟩ := T.bound hg hx
  obtain ⟨_,h'⟩ := T.support_of_δ (fun n => T.δ_pb_term hg hi sq (b n))
  exact ⟨_,h.trans h'⟩

/-- Sequence of multiples of one pair. -/
def pitch (l : Filter I) (z : A.F s) (n : I → ℕ) : T.Space s l :=
  T.stamp s l (fun j => n j • pair k z)

lemma cut_pitch (h : t ≤ s) (z) (n : I → ℕ) :
    T.cut h (T.pitch l z n) = T.pitch l (A.res h z) n := by
  unfold pitch
  rw [cut_stamp]; simp only [Atlas.resT,map_nsmul,Trop.map_pair]

lemma pitch_mono (z : A.F s) : Monotone (T.pitch l z) :=
  fun _ _ h => T.stamp_mono _ _ fun i =>
    nsmul_le_nsmul_left (Trop.pair_nonneg ..) (h i)

/-- Supported up to multiples of a pair. -/
def Shade (f : B ⟶ A.F s) (z : A.F s) (x : T.Space s l) : Prop :=
  ∃ a n, |x| ≤ T.relay l f a + T.pitch l z n

namespace Shade
variable {T} {z : A.F s} {x y : T.Space s l}

lemma one (hx : T.Shade f 1 x) : T.Shield f x := by
  obtain ⟨a,n,h⟩ := hx
  have : T.pitch (s := s) l 1 n = 0 := by unfold pitch; simp; exact map_zero _
  exact ⟨a,by rwa [this,add_zero] at h⟩

lemma adjust (hx : T.Shade f z x) (hy : T.Shield f (y-x)) :
    T.Shade f z y := by
  obtain ⟨a,n,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  refine ⟨b+a,n,?_⟩
  rw [map_add,add_assoc]
  simpa using (abs_add_le (y-x) x).trans (add_le_add hy hx)

lemma away {i : B ⟶ C} {a} (hi : IsPrincipal i.op a) (sq : i ≫ g = f)
    (e : f a * z = 1) (hx : T.Shield g x) : T.Shade f z x := by
  obtain ⟨c,h⟩ := hx
  choose b n hn using fun j => denom hi sq e (c j)
  refine ⟨b,n,h.trans ?_⟩
  change T.stamp _ _ _ ≤ T.stamp _ _ _ + T.stamp _ _ _
  rw [← map_add]; exact T.stamp_mono _ _ hn

lemma glue (d : Split s t u)
    (ht : T.Shade (f ≫ A.res d.left) (A.res d.left z) (T.cut d.left x))
    (hu : T.Shade (f ≫ A.res d.right) (A.res d.right z) (T.cut d.right x)) :
    T.Shade f z x :=
  let ⟨a,m,ht⟩ := ht
  let ⟨b,n,hu⟩ := hu
  ⟨a⊔b,m⊔n,T.glue_le d
    (by rw [cut_abs,map_add,cut_relay,cut_pitch]
        exact ht.trans (add_le_add (T.relay_mono _ le_sup_left) (T.pitch_mono _ le_sup_left)))
    (by rw [cut_abs,map_add,cut_relay,cut_pitch]
        exact hu.trans (add_le_add (T.relay_mono _ le_sup_right) (T.pitch_mono _ le_sup_right)))⟩

open Trop in
lemma pitch_meet {a b p q : A.F s}
    (ha : a*p=1) (hb : b*q=1) (hz : (a+b)*z=1) (n) :
    T.pitch l p n ⊓ T.pitch l q n ≤ T.pitch l z n := by
  rw [pitch,pitch,← stamp_inf]
  apply T.stamp_mono
  intro i
  rw [Pi.inf_apply]
  refine le_iff.mpr (fun v => ?_)
  rw [eval_inf,_root_.map_nsmul,_root_.map_nsmul,_root_.map_nsmul]
  have aux c r (hr : c*r=1) (h : v.val (a+b) ≤ v.val c) :
      eval v (pair k r) ≤ eval v (pair k z) := by
    rw [← WithZero.exp_le_exp,exp_eval_pair,exp_eval_pair]
    refine max_le_max le_rfl ?_
    calc
      _ = v.val (a+b) * v.val r * v.val z := by
        rw [mul_right_comm, ← _root_.map_mul,hz,_root_.map_one,one_mul]
      _ ≤ v.val c * v.val r * v.val z := mul_le_mul_left (mul_le_mul_left h _) _
      _ = _ := by rw [← _root_.map_mul,hr,_root_.map_one,one_mul]
  rcases le_max_iff.mp (v.val.map_add a b) with h|h
  · exact inf_le_left.trans (nsmul_le_nsmul_right (aux _ _ ha h) _)
  · exact inf_le_right.trans (nsmul_le_nsmul_right (aux _ _ hb h) _)

lemma merge {a b p q : A.F s}
    (ha : a*p=1) (hb : b*q=1) (hz : (a+b)*z=1)
    (hp : T.Shade f p x) (hq : T.Shade f q x) : T.Shade f z x := by
  obtain ⟨a',m,hp⟩ := hp
  obtain ⟨b',n,hq⟩ := hq
  refine ⟨a'⊔b',m⊔n,le_trans ?_ (add_le_add le_rfl (pitch_meet ha hb hz _))⟩
  rw [add_inf]
  exact le_inf
    (hp.trans (add_le_add (T.relay_mono _ le_sup_left) (T.pitch_mono _ le_sup_left)))
    (hq.trans (add_le_add (T.relay_mono _ le_sup_right) (T.pitch_mono _ le_sup_right)))

end Shade

/-- Supported with allowance for a denominator (where nonvanishing). -/
def Pocket (f : B ⟶ A.F s) (x : T.Space s l) (a : B) : Prop :=
  ∀ {t} (h : t ≤ s) {z}, (f ≫ A.res h) a * z = 1 →
    T.Shade (f ≫ A.res h) z (T.cut h x)

namespace Pocket
variable {T} {x : T.Space s l} {a b : B}

lemma cut (ha : T.Pocket f x a) (h : t ≤ s) :
    T.Pocket (f ≫ A.res h) (T.cut h x) a := by
  intro u g; rw [cut_cut,Category.assoc,A.comp]; exact ha _

lemma one (ha : T.Pocket f x 1) : T.Shield f x := by
  simpa only [A.id,Category.comp_id,cut_id] using
    (ha le_rfl (z := 1) (by simp)).one

lemma here (ha : T.Pocket f x a) {z} (e : f a * z = 1) : T.Shade f z x := by
  simpa only [A.id,Category.comp_id,cut_id] using
    ha le_rfl (z := z) (by rwa [A.id,Category.comp_id])

private lemma add_left (ha : T.Pocket f x a) (hb : T.Pocket f x b)
    (hua : IsUnit (f a)) {z} (e : f (a+b)*z=1) : T.Shade f z x := by
  rw [map_add] at e
  let d := split_cut (A.locus_le (f b))
  apply Shade.glue d
  · have he := congrArg (A.res d.left) e
    rw [map_mul,map_add,map_one] at he
    have hp := (hua.map (A.res d.left).hom).mul_val_inv
    have hq := ((A.res_unit d.left (f b)).mpr le_rfl).mul_val_inv
    exact Shade.merge hp hq he (ha _ hp) (hb _ hq)
  · have he := congrArg (A.res d.right) e
    rw [map_mul,map_add,map_one,A.res_off,add_zero] at he
    exact ha _ he

private lemma add_both (ha : T.Pocket f x a) (hb : T.Pocket f x b)
    {z} (e : f (a+b)*z=1) : T.Shade f z x := by
  let d := split_cut (A.locus_le (f a))
  apply Shade.glue d
  · have he := congrArg (A.res d.left) e
    rw [map_mul,map_one] at he
    exact add_left (ha.cut d.left) (hb.cut _) ((A.res_unit _ _).mpr le_rfl) he
  · have he := congrArg (A.res d.right) e
    rw [map_mul,map_add,map_add,map_one,A.res_off,zero_add] at he
    exact hb _ he

lemma add (ha : T.Pocket f x a) (hb : T.Pocket f x b) : T.Pocket f x (a+b) :=
  fun h _ e => add_both (ha.cut h) (hb.cut h) e

lemma zero : T.Pocket f x 0 := by
  intro t h z e
  rw [map_zero,zero_mul] at e
  have et : t = ⊥ := by
    apply le_bot_iff.mp; intro p hp
    exact (one_ne_zero ((map_one _).symm.trans
      ((congrArg (A.atPt p hp) e.symm).trans (map_zero _)))).elim
  subst t; exact ⟨0,0,(Subsingleton.elim ..).le⟩

lemma span {w : Set B} (hw : Ideal.span w = ⊤)
    (loc : ∀ a ∈ w, ∀ r, T.Pocket f x (r*a)) :
    T.Shield f x := by
  suffices ∀ a ∈ Ideal.span w, ∀ r, T.Pocket f x (r*a) from
    one (one_mul (1 : B) ▸ this 1 (by rw [hw]; trivial) 1)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact loc a ha
  | zero => intro; rw [mul_zero]; exact zero
  | add _ _ _ _ hx hy => intro; rw [mul_add]; exact add (hx _) (hy _)
  | smul _ _ _ hx => intro; rw [smul_eq_mul,← mul_assoc]; exact hx _

end Pocket
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

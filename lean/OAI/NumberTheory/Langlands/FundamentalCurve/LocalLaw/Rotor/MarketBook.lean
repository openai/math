module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.StateOps

/-!
# Infinitesimal rotations: finite markets as adaptive books

From affine pricing formulas to protocols and the three-setting
max comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local irreducible] Kernel.score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {K : Kernel D G} {E : Experiments D} {n : ℕ}

variable {i : Fin n}

section

omit [Group G] [TopologicalSpace G]

lemma Allowed.cont {F : ℝ → Tape D G n → ℝ} (h : Allowed i F) (s) : Continuous (F s) := by
  induction h with
  | affine => exact continuous_const
  | price => exact continuous_const.mul ((continuous_apply _).comp continuous_fst)
  | score => exact continuous_const.mul ((continuous_apply _).comp continuous_snd)
  | add _ _ h g => exact h.add g

lemma Allowed.congr {F : ℝ → Tape D G n → ℝ} (h : Allowed i F)
    (s) {p q} (hp : ∀ j, j < i → p j = q j) {x y : States G n} (hx : ∀ j, j.1 < i → x j = y j) :
    F s (tape K p x) = F s (tape K q y) := by
  induction h with
  | affine => rfl
  | price a j h => exact congrArg (a * ·) (hp j h)
  | score a k e f => simp only [tape,hp _ e,hp _ f,hx _ e,hx _ f]
  | add _ _ h g => exact congrArg₂ (·+·) h g

end

namespace MarketBook

variable (r : ∀ i : Fin n, Rule K i)

section
omit [Group G] [TopologicalSpace G]
variable (s : ℝ)

def iterate : ℕ → States G n → Fin n → ℝ
  | 0, _ => 1
  | m+1, x => fun i => (r i).ask s (tape K (iterate m x) x)

def cash (s) (x) := iterate r s (n+1) x

def bill (s) (x) := tape K (cash r s x) x

private lemma fixed (m) (x) (i : Fin n) (h : i.val < m) :
    iterate r s m x i = iterate r s (m+1) x i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    calc
      _ = (r i).ask s (tape K (iterate r s m x) x) := by rw [iterate]
      _ = (r i).ask s (tape K (iterate r s (m+1) x) x) :=
        (r i).allowed.congr s (fun j e => ih j (by omega)) (by simp)
      _ = _ := by symm; rw [iterate]

lemma price_rule (x i) : cash r s x i = (r i).ask s (bill r s x) := by
  unfold cash
  rw [fixed r s (n+1) x i (by omega), iterate]
  rfl

lemma price_past (i) {x y : States G n} (h : ∀ j, j.1 < i → x j = y j) :
    cash r s x i = cash r s y i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [price_rule r s x i, price_rule r s y i]
    exact (r i).allowed.congr s
      (fun j e => ih j e (fun k hk => h k (hk.trans e))) h

lemma center : cash r 0 seat = 1 := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [price_rule]
    exact ((r i).allowed.congr 0 ih (fun _ _ => rfl)).trans (r i).center

private lemma safe (hs : |s| ≤ 1) (m x i) : iterate r s m x i ∈ Ioo (1/2) 2 := by
  induction m generalizing i with
  | zero => norm_num [iterate]
  | succ m ih =>
    rw [iterate]
    exact (r i).safe s hs _ (fun j => Ioo_subset_Icc_self (ih j)) x

lemma valid {s} (hs : |s| ≤ 1) (x i) : cash r s x i ∈ band :=
  Ioo_subset_Icc_self (safe r s hs _ x i)

end

variable [IsTopologicalGroup G] [CompactSpace G]

lemma bill_cont (H : K.Good E) {s} (hs : |s| ≤ 1) : Continuous (bill r s) := by
  suffices ∀ m, Continuous (iterate r s m) from
    tape_cont H.toPresents (this _) (valid r hs) continuous_id
  intro m
  induction m with
  | zero => simpa only [show iterate r s 0 = fun _ => 1 by funext; rw [iterate]]
      using (continuous_const : Continuous (fun _ : States G n => (1 : Fin n → ℝ)))
  | succ m ih =>
    refine continuous_pi fun i => ?_
    simp only [iterate]
    exact ((r i).allowed.cont s).comp (tape_cont H.toPresents ih
      (fun x j => Ioo_subset_Icc_self (safe r s hs m x j)) continuous_id)

variable [T2Space G]

variable (K n) in
abbrev book : Book D where
  space := States G n
  mean := Haar _
  full := full_haar _
  I := Vtx G n
  K := Tag D G n
  i := Tag.i
  j := Tag.j
  f := Tag.f
  n := n
  cluster := Prod.fst
  lo _ := 1/2
  hi _ := 2
  read k p x := (tape K p x).2 k

private lemma mem {p} (hp : p ∈ (book K n).zone) (i) : p i ∈ band := ⟨hp.1 i, hp.2 i⟩

lemma represents (H : K.Good E) : (book K n).Represents E where
  positive _ := by change 0 < (1/2:ℝ); norm_num
  distinct k := Tag.ne k
  test k _ hp := Tag.valid k (mem hp)
  avoids k h _ hp a ha := (band_right (mem hp _) (mem hp _) (Tag.far k h a ha)).ne
  past k y z _ _ h := by
    change Tag D G n at k
    funext x
    have e := h k.i.1 (le_max_left _ k.j.1)
    have f := h k.j.1 (le_max_right k.i.1 _)
    change (tape K y x).2 k = (tape K z x).2 k
    simp only [tape,e,f]
  continuous k := by
    rw [continuousOn_iff_continuous_domRestrict]
    let S := (book K n).zone ×ˢ (univ : Set (States G n))
    exact (continuous_apply k).comp
      (tape_cont H.toPresents continuous_subtype_val.fst
        (fun v : S => mem v.prop.1) continuous_subtype_val.snd).snd
  calls p hp {J} _ e := by
    let z : J → ℝ := fun j => p (Prod.fst (e j))
    have hz : ∀ j, 0 < z j := fun _ => band_pos (mem hp _)
    let Q (s : (book K n).Sub e) : Probe D z :=
      { i := s.i
        j := s.j
        f := Tag.f s.k
        distinct := fun l => Tag.ne s.k (s.source.symm.trans
          ((congrArg e l).trans s.target))
        test := by unfold z; rw [s.source,s.target]; exact Tag.valid s.k (mem hp) }
    intro _ ι _ s c
    refine Eq.trans ?_ (H.calls_more z hz e (fun i => Q (s i)) c)
    refine Mean.congr _ fun x => congrArg (fun a => max (c-a) 0) (Finset.sum_congr rfl ?_)
    intro i _
    change _ = K.score (p (Prod.fst (e (s i).i))) (p (Prod.fst (e (s i).j)))
      (Tag.f (s i).k) (x (e (s i).i)) (x (e (s i).j))
    rw [(s i).source, (s i).target]
    rfl

def p (r : ∀ i : Fin n, Rule K i) (s : ℝ) : (book K n).Prices := fun i x => cash r s x i

abbrev obs (m : ℕ) := (book K n).Obs (p r (-1)) (p r 0) (p r 1) m

lemma obs_cash (a : ℝ) (j : Fin n) {m : ℕ} (e : j.val < m) :
    obs r m (a • fun x => cash r (-1) x j) (a • fun x => cash r 0 x j)
      (a • fun x => cash r 1 x j) :=
  @Book.Obs.price D (book K n) (p r (-1)) (p r 0) (p r 1) m a j e

lemma obs_tag (a : ℝ) (k : Tag D G n) {m : ℕ} (e : (max k.i.1 k.j.1).val < m) :
    obs r m (a • fun x => (bill r (-1) x).2 k) (a • fun x => (bill r 0 x).2 k)
      (a • fun x => (bill r 1 x).2 k) :=
  @Book.Obs.read D (book K n) (p r (-1)) (p r 0) (p r 1) m a k e

private lemma cone {F} (h : Allowed i F) :
    ObsCone (1/2) (obs r i.val)
      (fun x => F (-1) (bill r (-1) x))
      (fun x => F 0 (bill r 0 x))
      (fun x => F 1 (bill r 1 x)) := by
  induction h with
  | affine a b =>
    dsimp only
    rw [show a+b*0 = (1-1/2)*(a+b*(-1)) + (1/2)*(a+b*1) by ring]
    exact .aff _ _
  | price a j e => exact .basic (obs_cash r a j e)
  | score a k e f => exact .basic (obs_tag r a k (show max _ _ < i from max_lt e f))
  | add _ _ a b => exact .add a b

lemma protocol : (book K n).Protocol (1/2) (p r (-1)) (p r 0) (p r 1) where
  left i x := safe r _ (by simp) _ x i
  mid i x := safe r _ (by simp) _ x i
  right i x := safe r _ (by simp) _ x i
  causal i := by
    have e s : p r s i = fun x => (r i).ask s (bill r s x) :=
      funext (fun x => price_rule r s x i)
    rw [e,e 0,e 1]
    exact cone r (r i).allowed

end MarketBook

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

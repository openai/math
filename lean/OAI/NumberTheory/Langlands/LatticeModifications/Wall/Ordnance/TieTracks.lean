module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Tracks

Equal-speed lane of well gates with fixed slope. For any cap and list
of labels, high rigs give a track: all the gates on that list.

Evaluation bookkeeping. Partition and clipping rules hold literally
at every touch.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Set Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
variable {p : Birch A} {a : Aperture S} {μ : Set A.D.D → ℝ} {e : A.Epoch}
variable {X Y : A.Rig} {F : FieldOver R.toGround} {C : Scene S F}

namespace Birch.Sells
variable {v : Avenue A.D S} {i : v.Spot} {U : Set A.D.D} {c d : ℝ}
variable (h : p.Sells e μ a) (m : p.Mirrors)
include h

lemma avoids {f g : X.Notes} {b b'}
    (hf : p.tells X f b) (hg : p.tells X g b') (ind : b.Independent b')
    (y : X.Fingers) : y.eval f = 0 ∨ y.eval g = 0 := by
  by_contra! ne
  have day : X.farm.Day S.dim := e.armed.policy.day X
  obtain ⟨_,ctr⟩ := day.exists_pt y
  exact Set.disjoint_left.mp (h.localizes hf hg ind)
    ((day.mem_supp_iff ctr (h.eff hf)).mpr ((h.nonneg hf y).lt_of_ne ne.1.symm))
    ((day.mem_supp_iff ctr (h.eff hg)).mpr ((h.nonneg hg y).lt_of_ne ne.2.symm))

include m
lemma clip {f g : X.Notes} (hf : p.tells X f (v.well i U c)) (hg : p.tells X g (v.well i U d))
    (le : c ≤ d) (y : X.Fingers) : Rig.value f y = min (Rig.value g y) c := by
  apply le_antisymm (le_min (m.le h hf hg le y) (h.range hf y).2)
  refine m (fun a => min (a ⟨_,_,hg⟩) c ≤ a ⟨_,_,hf⟩)
    (isClosed_le ((continuous_apply _).min continuous_const) (continuous_apply _)) (min_le_left ..) ?_ y
  intro _ _ _ _ x z
  by_contra! lt
  obtain ⟨s,lo,hi⟩ := exists_between lt
  have hg := (h.valid hg).hitStone ((h.valid hf).stoneHeight_nonneg x z |>.trans lo.le)
    (lt_min_iff.mp hi).1
  exact lo.not_ge ((h.valid hf).le_stoneHeight (lt_min_iff.mp hi).2.le hg)

omit h m in
private lemma set_mono {U' : Set A.D.D} (hg : (v.well i U' c).Valid) (le : U ⊆ U')
    (x : C.Strings) z :
    (v.well i U c).stoneHeight x z ≤ (v.well i U' c).stoneHeight x z := by
  refine csSup_le (insert_nonempty ..) ?_
  rintro s (rfl | ⟨hs,j,hj,k⟩)
  · exact hg.stoneHeight_nonneg x z
  · exact hg.le_stoneHeight hs ⟨j,closure_mono (image_mono le) hj,k⟩
lemma pair {w f g : X.Notes} (hw : p.tells X w (v.well i univ c))
    (hf : p.tells X f (v.well i U c)) (hg : p.tells X g (v.well i Uᶜ c)) (y : X.Fingers) :
    y.eval w = max (y.eval f) (y.eval g) := by
  apply mul_left_cancel₀ A.positive.ne'
  rw [mul_max_of_nonneg _ _ A.positive.le]
  refine m (fun a => a ⟨_,_,hw⟩ = max (a ⟨_,_,hf⟩) (a ⟨_,_,hg⟩))
    (by apply isClosed_eq; exact continuous_apply _; apply Continuous.max <;> exact continuous_apply _)
    (max_self _).symm ?_ y
  intro _ _ _ _ x z
  refine le_antisymm (csSup_le (insert_nonempty ..) ?_)
    (max_le (set_mono (h.valid hw) (subset_univ U) x z)
      (set_mono (h.valid hw) (subset_univ Uᶜ) x z))
  rintro s (rfl | ⟨hs,j,hj,k⟩)
  · exact le_max_of_le_left ((h.valid hf).stoneHeight_nonneg x z)
  change _ ∈ closure (A.D.plaques.diagram '' univ) at hj
  rw [← union_compl_self U,image_union,closure_union] at hj
  rcases hj with q|q
  · exact le_max_of_le_left ((h.valid hf).le_stoneHeight hs ⟨j,q,k⟩)
  · exact le_max_of_le_right ((h.valid hg).le_stoneHeight hs ⟨j,q,k⟩)

end Birch.Sells
structure Drum (A : Ordnance S) where
  length : ℕ
  coast : Fin length → S.Coast
  slope : ℝ

namespace Drum
variable (r : Drum A)

abbrev wide : ℝ := 1/4

lemma wide_pos : 0 < wide := by unfold wide; norm_num
lemma wide_cash : Till.Cash wide := ⟨1/4, by norm_num [wide]⟩
lemma cap : A.depth * wide = A.ceiling := by unfold wide ceiling; ring

def plaza : Avenue A.D S := ⟨r.length,r.coast,.const 1⟩

abbrev I := Fin r.length
abbrev Labels := r.I → Set A.D.D
def whole : r.Labels := fun _ => univ
def part (U : r.Labels) : r.plaza.Batch r.I := ⟨id,U⟩

def Read (U : r.Labels) := ∀ i, r.plaza.Ok i (U i)

def Track (p : Birch A) (U : r.Labels) (c : ℝ) (d : X.Notes) : Prop :=
  ∃ g, (r.part U).Receipted (fun _ => A.depth * c) g p ∧ d = r.slope • ∑ i, g i

structure Sound (a : Aperture S) (w : S.Panel → ℝ) : Prop where
  tuned : A.Tuned
  width : r.plaza.Width a w r.slope
  apart : Pairwise (fun i j => (r.coast i).Apart (r.coast j))
  slope : 0 < r.slope
  cash : Till.Cash r.slope

lemma read_whole : r.Read r.whole := fun i => Avenue.Ok.univ _ i

variable {r} {w : S.Panel → ℝ} {U : r.Labels} {c : ℝ}

lemma Read.compl (h : r.Read U) : r.Read (fun i => (U i)ᶜ) :=
  fun i => ⟨A.D.plaques.alg.compl_mem (h i).1,
    fun j hj => by rw [preimage_compl,(h i).2 j hj]⟩

lemma Read.valid (h : r.Read U) : (r.part U).Valid :=
  ⟨h,fun _ _ ne eq => (ne eq).elim⟩

lemma Sound.plaza (v : r.Sound a w) : r.plaza.Sound A.ceiling 1 A.ceiling :=
  Avenue.Valid.plain_sound (v := r.plaza)
    ⟨v.apart,.const zero_lt_one, fun _ _ => ⟨1,Rat.cast_one.symm⟩⟩
    (cap ▸ mul_pos A.positive wide_pos)

lemma Sound.tracks (v : r.Sound a w) (h : p.Sells e μ a) (read : r.Read U)
    (cp : 0 < c) (hi : c ≤ wide) (cash : Till.Cash c) :
    ∀ᶠ X : A.Rig in atTop, ∃ d : X.Notes, r.Track p U c d := by
  have allows : Arcade.Allows (R := R) A.ceiling (A.depth * c) := by
    refine ⟨?_,mul_pos A.positive cp,(mul_le_mul_of_nonneg_left hi A.positive.le).trans_eq cap⟩
    obtain ⟨q,k⟩ := v.tuned.note
    obtain ⟨s,rfl⟩ := cash
    exact ⟨q*s,by rw [k, Rat.cast_mul,mul_right_comm]⟩
  filter_upwards [Avenue.Batch.receipts read.valid v.plaza h (fun _ => allows)]
  rintro X ⟨g,hg⟩
  exact ⟨_,g,hg,rfl⟩
private lemma tick (v : r.Sound a w) (h : p.Sells e μ a)
    {g : r.I → X.Notes} (t : (r.part U).Receipted (fun _ => A.depth * c) g p)
    (y : X.Fingers) :
    ∃ o : Option r.I, ∀ i, some i ≠ o → y.eval (g i) = 0 := by
  by_cases ex : ∃ i, y.eval (g i) ≠ 0
  · obtain ⟨j,n⟩ := ex
    exact ⟨some j,fun i ne =>
      (h.avoids (t i) (t j) (.inl (v.apart fun e => ne (congrArg some e))) y).resolve_right n⟩
  exact ⟨none, fun i _ => of_not_not fun n => ex ⟨i,n⟩⟩

private lemma solo (o : Option r.I) (y : X.Fingers) (g : r.I → X.Notes)
    (z : ∀ i, some i ≠ o → y.eval (g i) = 0) :
    y.eval (r.slope • ∑ i, g i) = o.elim 0 (fun i => r.slope * y.eval (g i)) := by
  rw [map_smul,map_sum]
  cases o with
  | none => simp [z]
  | some i =>
    rw [Finset.sum_eq_single i (fun _ _ ne => z _ (by simp [ne])) (by simp)]
    rfl
namespace Track
variable {f g d : X.Notes}
variable (v : r.Sound a w) (h : p.Sells e μ a) (m : p.Mirrors)

lemma pull (h : p.Sells e μ a) (t : r.Track p U c f) (a : X.Arrow Y) :
    r.Track p U c (a.transplant.fee f) := by
  obtain ⟨g,t,rfl⟩ := t
  exact ⟨_,t.on h a, by rw [map_smul,map_sum]⟩

lemma price (t : r.Track p U c f) :
    ∃ g, (r.part U).Receipted (fun _ => A.depth * c) g p ∧
      f = Avenue.Batch.price g (fun _ => r.slope) := by
  obtain ⟨g,t,rfl⟩ := t
  exact ⟨g,t,Finset.smul_sum ..⟩

include v h

lemma fee (read : r.Read U) (t : r.Track p U c f) : Rig.GoodFee w f := by
  obtain ⟨g,b,rfl⟩ := t.price
  simpa only [one_smul] using b.goodFee h read.valid v.plaza v.width zero_lt_one
    (fun _ => v.slope.le) (fun _ => by simp)

lemma rat (t : r.Track p U c f) : RealCoeff.Rational f := by
  obtain ⟨g,b,rfl⟩ := t.price
  exact b.rational h (fun _ => v.cash)

lemma high (t : r.Track p U wide f) (y : X.Fingers) :
    y.eval f ≤ r.slope * wide := by
  obtain ⟨g,t,rfl⟩ := t
  obtain ⟨o,z⟩ := tick v h t y
  rw [solo o y g z]
  cases o with
  | none => exact mul_nonneg v.slope.le wide_pos.le
  | some i =>
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ A.positive).mp (h.range (t i) y).2)
      v.slope.le

include m

lemma clip (tf : r.Track p U wide f) (tg : r.Track p U c g)
    (cp : 0 ≤ c) (le : c ≤ wide) (y : X.Fingers) :
    y.eval g = min (y.eval f) (r.slope * c) := by
  obtain ⟨f,t,rfl⟩ := tf
  obtain ⟨g,s,rfl⟩ := tg
  have each (i) : y.eval (g i) = min (y.eval (f i)) c := by
    apply mul_left_cancel₀ A.positive.ne'
    rw [mul_min_of_nonneg _ _ A.positive.le]
    exact h.clip m (v := r.plaza) (i := i) (U := U i) (s i) (t i)
      (mul_le_mul_of_nonneg_left le A.positive.le) y
  obtain ⟨o,z⟩ := tick v h t y
  rw [solo o y f z, solo o y g (fun i ne => by rw [each,z i ne,min_eq_left cp])]
  cases o with
  | none => exact (min_eq_left (mul_nonneg v.slope.le cp)).symm
  | some i => exact (congrArg (r.slope * ·) (each i)).trans (mul_min_of_nonneg _ _ v.slope.le)
lemma split (td : r.Track p r.whole c d) (tf : r.Track p U c f)
    (tg : r.Track p (fun i => (U i)ᶜ) c g) (y : X.Fingers) :
    (y.eval f = y.eval d ∧ y.eval g = 0) ∨ (y.eval f = 0 ∧ y.eval g = y.eval d) := by
  obtain ⟨d,b,rfl⟩ := td
  obtain ⟨f,s,rfl⟩ := tf
  obtain ⟨g,t,rfl⟩ := tg
  have eq (i) : y.eval (d i) = max (y.eval (f i)) (y.eval (g i)) :=
    h.pair m (v := r.plaza) (i := i) (U := U i) (b i) (s i) (t i) y
  obtain ⟨o,z⟩ := tick v h b y
  rw [solo o y d z,
    solo o y f (fun i ne => le_antisymm
      ((le_max_left ..).trans_eq ((eq i).symm.trans (z i ne))) (h.nonneg (s i) y)),
    solo o y g (fun i ne => le_antisymm
      ((le_max_right ..).trans_eq ((eq i).symm.trans (z i ne))) (h.nonneg (t i) y))]
  cases o with
  | none => exact .inl ⟨rfl,rfl⟩
  | some i =>
    simp only [Option.elim, eq]
    rcases h.avoids (s i) (t i) (.inr ⟨rfl,disjoint_compl_right⟩) y with l|r
    · rw [l,max_eq_right (h.nonneg (t i) y)]
      exact .inr ⟨mul_zero _,rfl⟩
    · rw [r,max_eq_left (h.nonneg (s i) y)]
      exact .inl ⟨rfl,mul_zero _⟩

end Track
variable (r)

def LossRate (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ)
    (w : S.Panel → ℝ) (L : ℝ) : Prop :=
  ∀ {X : A.Rig} {U} {d : X.Notes}, r.Read U → r.Track p U wide d →
    (e.seed X).delta 1 (X.farm.hrz w) 0 d ≤ L * ∑ i, μ (U i)

variable {r}
lemma Sound.loss (v : r.Sound a w) (h : p.Sells e μ a)
    (nn : ∀ U ∈ A.D.plaques.large, 0 ≤ μ U) :
    ∃ L > 0, r.LossRate p e μ w L := by
  let c := A.depth * wide
  let l (i) := 1 / R.wellVol (r.coast i).stab * wide * r.slope ^ (S.dim + 1) /
    (S.dim + 1).factorial / r.plaza.w.jacobian
  obtain ⟨k,b⟩ := (finite_range l).bddAbove
  let L := max 1 k
  refine ⟨L,lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro X U d read t
  obtain ⟨g,s,rfl⟩ := t.price
  apply (mul_le_mul_iff_right₀ A.positive).mp
  rw [seed_currency]
  have e := s.pay h read.valid v.plaza.toValid w (fun _ => r.slope)
  rw [← mul_assoc,Finset.mul_sum]
  apply le_of_eq_of_le e
  refine Finset.sum_le_sum fun i _ => ?_
  have up : l i ≤ L := (b (mem_range_self i)).trans (le_max_right ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left up A.positive.le) (nn _ (read i).1))
  change μ (U i) / R.wellVol (r.coast i).stab * c * _ / _ / r.plaza.w.jacobian ≤ _
  apply le_of_eq
  dsimp only [c,l]
  ring
end Drum
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

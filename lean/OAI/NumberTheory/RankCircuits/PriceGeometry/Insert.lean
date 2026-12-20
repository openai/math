module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Compact
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant
import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ}

open OAI.NumberTheory.RankCircuits

lemma minorant (q : FlexPrice T v) [Finite X] (L : Layout T X)
    (t : X → K) {w : ℝ} (hw : 0 < w)
    (hsoft : ∀ (n : ℕ) (I : Type) (_ : Fintype I) (f : I → (Fin n → X) → K),
      q.val (L.pow n) (∑ i, f i) ≤ soft w (fun i => q.val (L.pow n) (f i))) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v,
      (∀ {Y : Type} [Finite Y] (M : Layout T Y) u, r.val M u ≤ q.val M u) ∧
      r.val L t = q.val L t := by
  obtain ⟨m,hle,hfold,hpin⟩ := Envelope.exists_minorant q hw L t

  let r : QPrice T v true 1 := {
    val := m.val
    val_eq_bot := m.val_eq_bot
    val_tmul := m.val_tmul
    val_smul := by simp [m.val_smul]
    mono_kernel hf hi := m.mono_kernel hf (fun ⟨x,y⟩ => ColumnBound.true_iff.mp (hi x) y)
    binary _ _ := by
      refine ⟨w * Real.log (Fintype.card Bool), ?_⟩
      intro Y _ L _ t u
      let f (b : Bool) := if b then t else u
      rw [show t + u = ∑ b, f b by simp [f]]
      exact (hfold L f).trans (soft_le_add_log_card hw.le (by rintro (_|_) <;> simp [f]))
  }
  refine ⟨_,r.toUnitPrice m.ultra,hle, (hle _ _).antisymm ?_⟩
  by_contra! hlt
  obtain ⟨n,I,_,f,hf,hh⟩ := (hpin _ hlt).exists
  have h := hsoft n I inferInstance f
  rw [hf,q.val_tpow] at h
  exact h.not_gt hh


variable [Nonempty S] (p : Price W v) (q : FlexPrice T v) (a : S → T)

structure Pin (S K : Type) [Field K] where
  X : Type
  [fin : Finite X]
  lay : Layout S X
  t : X → K
  nz : t ≠ 0

attribute [local instance] Pin.fin

def Pin.holds (i : Pin S K) : Prop :=
  q.val (i.lay.map a) i.t = p.val i.lay i.t

def Minor (q r : FlexPrice T v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout T X) t, r.val L t ≤ q.val L t

variable (he : ∀ {X : Type} [Finite X] (L : Layout S X) t,
    q.val (L.map a) t = p.val L t)
include he

lemma minor_one (i : Pin S K) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v, Minor q r.toFlexPrice ∧ i.holds p r.toFlexPrice a := by
  let s := insert (Classical.arbitrary S) i.lay.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  let w := if W s = 0 then 1 else W s
  have hw : 0 < w := by
    unfold w
    split
    · exact zero_lt_one
    · exact lt_of_le_of_ne (p.width_nonneg _ hs) (Ne.symm ‹_›)
  obtain ⟨W',r,h1,h2⟩ := minorant q (i.lay.map a) i.t hw (by
    intro n I _ f
    rw [show (i.lay.map a).pow n = (i.lay.pow n).map a from (Layout.map_pi ..).symm]
    simp only [he]
    refine (p.val_sum_le_soft hs ((i.lay.supp_pow n).trans (by simp [s])) f).trans ?_
    unfold w
    split
    · rename_i h
      rw [h,soft_zero]
      exact Finset.sup_le fun j _ => le_soft zero_le_one (fun k => p.val _ (f k)) j
    · exact le_rfl)
  exact ⟨W',r,h1,h2.trans (he _ _)⟩

lemma minor_finite (s : Finset (Pin S K)) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v,
      Minor q r.toFlexPrice ∧ ∀ i ∈ s, i.holds p r.toFlexPrice a := by
  have claim : ∃ i : Pin S K, ∀ r : FlexPrice T v, Minor q r → i.holds p r a →
      ∀ j ∈ s, j.holds p r a := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨Unit, Layout.atom (Classical.arbitrary S) Unit, 1, one_ne_zero⟩,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨i,ih⟩ := ih
      refine ⟨⟨_,i.lay.prod j.lay, _, tmul_ne_zero i.nz j.nz⟩, ?_⟩
      intro r hr h
      simp only [Pin.holds, Layout.map_prod, r.val_tmul,p.val_tmul] at h
      have hi := (hr _ _).trans_eq (he i.lay i.t)
      have hj := (hr _ _).trans_eq (he j.lay j.t)
      rcases hi.eq_or_lt with hi'|hi'
      · rcases hj.eq_or_lt with hj'|hj'
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl|hk
          · exact hj'
          · exact ih r hr hi' _ hk
        · exact False.elim ((WithBot.add_lt_add_of_le_of_lt
            (mt r.val_eq_bot.mp i.nz) hi hj').ne h)
      · exact False.elim ((WithBot.add_lt_add_of_lt_of_le
          (mt r.val_eq_bot.mp j.nz) hi' hj).ne h)
  obtain ⟨i,hi⟩ := claim
  obtain ⟨_,r,hr,h⟩ := minor_one p q a he i
  exact ⟨_,r,hr,hi _ hr h⟩

lemma minor_ext :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v, Minor q r.toFlexPrice ∧ r.Extends a p := by
  choose Ws ps hps hi using minor_finite p q a he
  let u : Ultrafilter (Finset (Pin S K)) := Ultrafilter.of atTop
  obtain ⟨_,r,hr,_⟩ := compact u ps (by
    intro x y
    refine ⟨q.real (Layout.wire x y (Fin 2)) (wire _ K) / Real.log 2, .of_forall fun s => ?_⟩
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← WithBot.coe_le_coe]
    have hh := (hps s (Layout.wire x y (Fin 2)) (wire _ K)).trans (q.val_le_real _ _)
    rw [(ps s).val_wire] at hh
    simpa [d] using hh)
  refine ⟨_,r,fun M u => le_of_tendsto (hr M u) (.of_forall fun s => hps s M u),?_⟩
  intro X _ L t
  rcases eq_or_ne t 0 with rfl|ht
  · simp
  let i : Pin S K := ⟨X,L,t,ht⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hr _ _) tendsto_const_nhds ?_
  filter_upwards [show ∀ᶠ s : Finset (Pin S K) in u, {i} ≤ s from Ultrafilter.of_le _ (eventually_ge_atTop ({i} : Finset (Pin S K)))]
    with s hs
  exact hi s i (hs (Finset.mem_singleton_self i))

omit he


def mix (c : ℝ) (x y : WithBot ℝ) := scaleBot (1-c) x + scaleBot c y

lemma mix_self (c : ℝ) (x : WithBot ℝ) : mix c x x = x := by
  induction x <;> simp [-WithBot.coe_mul,mix, scaleBot_coe, ← WithBot.coe_add, ← add_mul]

lemma mix_add (c : ℝ) (x y x' y' : WithBot ℝ) :
    mix c (x+x') (y+y') = mix c x y + mix c x' y' := by
  simp only [mix,scaleBot_add]
  exact add_add_add_comm ..

def blend (q r : FlexPrice T v) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    FlexPrice T v where
  val M u := mix c (q.val M u) (r.val M u)
  ultra := q.ultra
  val_eq_bot := by simp [mix,q.val_eq_bot,r.val_eq_bot]
  val_tmul := by intros; rw [q.val_tmul,r.val_tmul,mix_add]
  val_smul := by intros; rw [q.val_smul,r.val_smul,mix_add,mix_self]
  mono_kernel hf hi h :=
    add_le_add (scaleBot_mono (sub_nonneg.mpr hc.2) (q.mono_kernel hf hi h))
      (scaleBot_mono hc.1 (r.mono_kernel hf hi h))


lemma insert_convex {W₁ W₂ : Finset T → ℝ} {q : Price W₁ v} {r : Price W₂ v}
    (hq : q.Extends a p) (hr : r.Extends a p) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    ∃ W' : Finset T → ℝ, ∃ p' : Price W' v, p'.Extends a p ∧
      ∀ x y, p'.d x y ≤ (1-c)*q.d x y + c*r.d x y := by
  obtain ⟨_,p',hp,h⟩ := minor_ext p (blend q.toFlexPrice r.toFlexPrice hc) a (by
    intros
    change mix c _ _ = _
    rw [hq _ _,hr _ _,mix_self])
  refine ⟨_,p',h, fun x y => ?_⟩
  have hh := hp (Layout.wire x y (Fin 2)) (wire _ K)
  change p'.val _ _ ≤ mix c _ _ at hh
  rw [p'.val_wire,q.val_wire,r.val_wire,mix,scaleBot_coe,scaleBot_coe,
    ← WithBot.coe_add,WithBot.coe_le_coe,← mul_assoc,← mul_assoc c,← add_mul] at hh
  exact le_of_mul_le_mul_right hh (Real.log_pos (by simp))

open WireGeometry

variable (l r : T → S) (t : T → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
include ht

lemma insert_finite (s : Finset T) :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i ∈ s, ∀ x, q.d (.inl x) (.inr i) ≤
        (1-t i)*p.d x (l i) + t i*p.d x (r i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,p.pull (Sum.elim id l),Extends.pull (Extends.refl p),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨_,q,hq,hd⟩ := ih
    let f (x : S) : S ⊕ T → S ⊕ T := Sum.elim Sum.inl
      (fun j => if j = i then .inl x else .inr j)
    have hh (x : S) : (q.pull (f x)).Extends Sum.inl p := Extends.pull (a := f x) (b := Sum.inl) hq
    obtain ⟨_,q',hq',hd'⟩ := insert_convex p Sum.inl (hh (l i)) (hh (r i)) (ht i)
    refine ⟨_,q',hq', fun j hj x => (hd' _ _).trans ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp [f,hq.d]
    · simpa [f,ne_of_mem_of_not_mem hj hi,← add_mul] using hd j hj x


lemma insert_full :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i, Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i) := by
  choose Ws qs hq hd using insert_finite p l r t ht
  let u : Ultrafilter (Finset T) := Ultrafilter.of atTop
  have hh (i : T) : ∀ᶠ s : Finset T in u, i ∈ s :=
    ((eventually_ge_atTop ({i} : Finset T)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ h => h (Finset.mem_singleton_self i)
  obtain ⟨_,q,hv,hqd,_⟩ := compact u qs (by
    let x := Classical.arbitrary S
    have hb (y) : ∃ C, ∀ᶠ s in u, (qs s).d (.inl x) y ≤ C := by
      cases y with
      | inl y => exact ⟨_, .of_forall fun s => (Extends.d (hq s) x y).le⟩
      | inr i => exact ⟨_, (hh i).mono fun s hi => hd s _ hi _⟩
    intro y z
    obtain ⟨_,hy⟩ := hb y
    obtain ⟨_,hz⟩ := hb z
    exact ⟨_, (hy.and hz).mono fun s h =>
      ((qs s).d_triangle ..).trans (add_le_add ((qs s).d_comm .. ▸ h.1) h.2)⟩)
  have he : q.Extends Sum.inl p :=
    fun L t => tendsto_nhds_unique_of_eventuallyEq (hv _ _) tendsto_const_nhds
      (.of_forall fun s => hq s L t)

  refine ⟨_,q,he, fun i => ?_⟩
  have h (x) := le_of_tendsto (hqd _ _) ((hh i).mono fun s hi => hd s _ hi x)
  have tri := q.d_triangle (.inl (l i)) (.inr i) (.inl (r i))
  have h₁ := h (l i)
  have h₂ := h (r i)
  rw [q.d_comm,p.d_comm] at h₂
  rw [p.d_self] at h₁ h₂
  rw [Between, he.d]
  rw [he.d] at tri
  constructor <;> linarith only [tri,h₁,h₂]

omit [Nonempty S] in
public theorem insert_many :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i, Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i) := by
  cases isEmpty_or_nonempty T
  · exact ⟨_,p.pull (Sum.elim id l),Extends.pull (Extends.refl p),isEmptyElim⟩
  · have : Nonempty S := Nonempty.map l inferInstance
    exact insert_full p l r t ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

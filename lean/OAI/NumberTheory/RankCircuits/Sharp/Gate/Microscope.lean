module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Rates

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Filter Spectrum

namespace Microscope

abbrev Index := Finset {x : ℝ // x ≠ 0} × OrderDual {x : ℝ // 0 < x}



def ultra : Ultrafilter Index := Ultrafilter.of atTop
abbrev flt : Filter Index := ultra

lemma large (i : Index) : ∀ᶠ j in flt, i ≤ j :=
  (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)

lemma all {F : Index → Type} [∀ i, Nonempty (F i)] {p : ∀ i, F i → Prop}
    (h : ∀ x : ∀ i, F i, ∀ᶠ i in flt, p i (x i)) :
    ∀ᶠ i in flt, ∀ x, p i x := by
  have aux (i : Index) : ∃ a, p i a → ∀ x, p i x := by
    by_cases h : ∀ x, p i x
    · exact ⟨Classical.ofNonempty,fun _ => h⟩
    obtain ⟨a,ha⟩ := not_forall.mp h
    exact ⟨a,fun e => (ha e).elim⟩
  choose a ha using aux
  exact (h a).mono ha

abbrev Big (A : Type 1) := Germ flt A

variable {A : Type 1}

def mk (x : Index → A) : Big A := (x : Big A)

@[elab_as_elim]
lemma ind {p : Big A → Prop} (x : Big A) (h : ∀ x, p (mk x)) : p x :=
  Germ.inductionOn x h

lemma equal {x y : Index → A} :
    mk x = mk y ↔ ∀ᶠ i in flt, x i = y i :=
  Germ.coe_eq

lemma byRow {x y : Index → A} (h : ∀ i, x i = y i) : mk x = mk y :=
  congrArg _ (funext h)

lemma pred (p : A → Prop) (x) :
    Germ.LiftPred p (mk x) ↔ ∀ᶠ i in flt, p (x i) := Iff.rfl

lemma plus [Add A] (x y : Index → A) : mk x + mk y = mk (fun i => x i + y i) := rfl
lemma minus [Neg A] (x : Index → A) : - mk x = mk (fun i => -x i) := rfl
lemma times [Mul A] (x y : Index → A) : mk x * mk y = mk (fun i => x i * y i) := rfl
lemma zero [Zero A] : (0 : Big A) = mk (fun _ => 0) := rfl
lemma one [One A] : (1 : Big A) = mk (fun _ => 1) := rfl
lemma scale {K : Type} [SMul K A] (c : K) (x : Index → A) :
    c • mk x = mk (fun i => c • x i) := rfl

variable {K : Type} [Field K] [CommRing A]

@[implicit_reducible] def bigAlg [Algebra K A] : Algebra K (Big A) :=
  Algebra.ofModule
    (by
      intro c x y
      induction x using ind; induction y using ind
      simp only [times,scale,smul_mul_assoc])
    (by
      intro c x y
      induction x using ind; induction y using ind
      simp only [times,scale,mul_smul_comm])

attribute [local instance] bigAlg

section
variable [Algebra K A]

def lift (f : Index → A →ₗ[K] A) : Big A →ₗ[K] Big A where
  toFun := Germ.map' (fun x i => f i (x i))
    (fun _ _ h => h.mono (fun _ hi => congrArg _ hi))
  map_add' x y := by
    induction x using ind with | _ x =>
    induction y using ind with | _ y =>
    exact byRow (fun i => map_add (f i) (x i) (y i))
  map_smul' c x := by
    induction x using ind with | _ x =>
    exact byRow (fun i => map_smul (f i) c (x i))

lemma apply (f : Index → A →ₗ[K] A) (x) :
    lift f (mk x) = mk (fun i => f i (x i)) := rfl

lemma commute {f g : Index → A →ₗ[K] A} (h : ∀ i, Function.Commute (f i) (g i)) :
    Function.Commute (lift f) (lift g) := by
  intro x
  induction x using ind with | _ x => exact byRow (fun i => h i (x i))

end

/-! ## Sums -/

section

variable {F : Index → Type} [∀ i, Fintype (F i)]

def Total (f : (∀ i, F i) → Big A) (x : Big A) :=
  ∃ g : ∀ i, F i → A,
    (∀ j, f j = mk (fun i => g i (j i))) ∧ x = mk (fun i => ∑ k, g i k)

variable {f g : (∀ i, F i) → Big A} {x y : Big A}

lemma total_zero : Total (fun _ : ∀ i, F i => 0) (0 : Big A) :=
  ⟨fun _ _ => 0,fun _ => rfl,by rw [zero]; simp only [Finset.sum_const_zero]⟩

lemma total_add (hf : Total f x) (hg : Total g y) : Total (fun j => f j + g j) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  exact ⟨fun i k => a i k + b i k,
    fun j => by simp only [ha,hb,plus],by simp only [plus, Finset.sum_add_distrib]⟩


lemma total_right (h : Total f x) (y) : Total (fun j => f j * y) (x*y) := by
  obtain ⟨a,ha,rfl⟩ := h
  induction y using ind with | _ y =>
  exact ⟨fun i k => a i k * y i,
    fun j => by simp only [ha,times], by simp only [times, Finset.sum_mul]⟩

lemma total_map [Algebra K A] (h : Total f x) (l : Index → A →ₗ[K] A) :
    Total (fun j => lift l (f j)) (lift l x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨fun i k => l i (a i k), fun j => by simp only [ha,apply],by simp only [apply,map_sum]⟩

variable [∀ i, Nonempty (F i)]

lemma total_unique (h : Total f x) (g : Total f y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  have e : ∀ᶠ i in flt, ∀ j, a i j = b i j :=
    all (fun j => equal.mp ((ha j).symm.trans (hb j)))
  exact equal.mpr (e.mono fun i hi => by rw [funext hi])

lemma total_subgroup (V : AddSubgroup A) (h : Total f x)
    (hf : ∀ j, Germ.LiftPred (· ∈ V) (f j)) :
    Germ.LiftPred (· ∈ V) x := by
  obtain ⟨a,ha,rfl⟩ := h
  simp only [ha,pred] at hf ⊢
  have e : ∀ᶠ i in flt, ∀ j, a i j ∈ V := all hf
  exact e.mono fun i hi => V.sum_mem (fun j _ => hi j)

end

/-! ## Action -/

variable [Algebra K A] {S : Scene} (p : Action S K A)

def action : Action S K (Big A) where
  e F U := lift (fun _ => p.e F U)
  univ F x := by
    induction x using ind
    simp only [apply,p.univ]
  empty F x := by
    induction x using ind
    simp only [apply,p.empty,zero]
  cut F _ _ _ h x := by
    induction x using ind
    simp only [apply,plus,p.cut F h]
  inter F _ _ hu hv x := by
    induction x using ind
    simp only [apply,p.inter F hu hv]
  one F _ hu h0 := by simp only [one,apply,p.one F hu h0]
  one_zero F _ hu h0 := by simp only [one,apply,p.one_zero F hu h0,zero]
  mul F _ _ _ hu hv hw h := by
    intro a b ha hb
    induction a using ind; induction b using ind
    simp only [times,apply,equal] at *
    exact (ha.and hb).mono fun _ g => p.mul F hu hv hw h g.1 g.2
  cross h := by
    intro a ha
    induction a using ind
    simp only [apply,equal] at *
    exact ha.mono fun _ g => p.cross h g

lemma cut_big (n : Normal S) (c : ℝ) :
    n.cut (action p) c = lift (fun _ => n.cut p c) := rfl

lemma lift_bound (f : Index → A →ₗ[K] A) {n : Normal S} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ i in flt, ∀ x, Below n p c (f i x))
    (x : Big A) : Below n (action p) c (lift f x) := by
  induction x using ind
  refine ⟨hc, ?_⟩
  simp only [cut_big,apply,equal]
  exact h.mono fun _ hi => (hi _).eq

/-! ## Horizontal partitions -/

def Stable (V : AddSubgroup A) :=
  ∀ (F : Frame S) U, IsCell U → ∀ x ∈ V, p.e F U x ∈ V

structure Piece where
  l : A →ₗ[K] A
  comm F U : IsCell U → Function.Commute l (p.e F U)
  idem x : l (l x) = l x
  mem V (h : Stable p V) : ∀ x ∈ V, l x ∈ V

variable {p}

lemma Piece.commCut (s : Piece p) (n : Normal S) {c : ℝ} (hc : c ≠ 0) :
    Function.Commute s.l (n.cut p c) :=
  s.comm _ _ (isCell_half _ hc)

def Piece.cut (s : Piece p) {n : Normal S} (hn : n.Horizontal)
    {c : ℝ} (hc : c ≠ 0) : Piece p where
  l := (n.cut p c).comp s.l
  comm F U hu := (hn.comm hu hc).comp_left (s.comm F U hu)
  idem x := by
    simp only [LinearMap.comp_apply]
    rw [s.commCut n hc _, s.idem]
    exact (n.below p hc _).eq
  mem V h x hx := h _ _ (isCell_half _ hc) _ (s.mem V h x hx)

def Piece.Decides (s : Piece p) (c : ℝ) :=
  (∀ x, Below (hdir S) p c (s.l x)) ∨
  (∀ x, Below (-hdir S) p (-c) (s.l x))

lemma Piece.Decides.cut {s : Piece p} {c : ℝ} (h : s.Decides c)
    {n : Normal S} (hn : n.Horizontal) {d : ℝ} (hd : d ≠ 0) :
    (s.cut hn hd).Decides c := by
  have e (x) : (s.cut hn hd).l x = s.l (n.cut p d x) :=
    (s.commCut n hd x).symm
  unfold Piece.Decides
  simp only [e]
  exact h.imp (fun g _ => g _) (fun g _ => g _)

variable (p)

structure Partition (t : Finset {x : ℝ // x ≠ 0}) where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  piece : J → Piece p
  dec j : ∀ c ∈ t, (piece j).Decides c
  total x : ∑ j, (piece j).l x = x

attribute [instance] Partition.fin Partition.ne

lemma parts (t) : Nonempty (Partition p t) := by
  classical
  induction t using Finset.induction with
  | empty =>
    let s : Piece p :=
      ⟨LinearMap.id, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ => id⟩
    exact ⟨⟨Unit, fun _ => s, by simp, by simp [s]⟩⟩
  | @insert c t _ ih =>
    let z := ih.some
    have h := c.property
    have hn := neg_ne_zero.mpr h
    let f (j : z.J) := (z.piece j).cut Normal.horiz_pos h
    let g (j : z.J) := (z.piece j).cut Normal.horiz_neg hn
    refine ⟨⟨z.J ⊕ z.J, Sum.elim f g, ?_, ?_⟩⟩
    · intro j d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · cases j
        · exact Or.inl (fun _ => Normal.below _ _ h _)
        · exact Or.inr (fun _ => Normal.below _ _ hn _)
      cases j
      · exact (z.dec _ _ hd).cut Normal.horiz_pos h
      · exact (z.dec _ _ hd).cut Normal.horiz_neg hn
    · intro x
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Eq.trans (Finset.sum_congr rfl (fun j _ =>
        (hdir S).split p h ((z.piece j).l x))) (z.total x)

def row (i : Index) := (parts p i.1).some

def pr (j : ∀ i, (row p i).J) (i : Index) := ((row p i).piece (j i)).l

lemma split_decides (j) {c : ℝ} (hc : c ≠ 0) :
    (∀ x, Below (hdir S) (action p) c (lift (pr p j) x)) ∨
    (∀ x, Below (-hdir S) (action p) (-c) (lift (pr p j) x)) := by
  have e : ∀ᶠ i in flt, ((row p i).piece (j i)).Decides c := by
    apply (large ({⟨c,hc⟩}, ⟨1,one_pos⟩)).mono
    intro i hi
    exact (row p i).dec _ ⟨c,hc⟩ (hi.1 (Finset.mem_singleton_self _))
  unfold Piece.Decides at e
  exact (Ultrafilter.eventually_or.mp e).imp (lift_bound _ _ hc)
    (lift_bound _ _ (neg_ne_zero.mpr hc))

def eps (i : Index) : ℝ := i.2.1

lemma eps_pos (i) : 0 < eps i := i.2.2

def offset (l : Line) (i : Index) := if l.fst < l.snd then eps i else -eps i

lemma offset_ne (l i) : offset l i ≠ 0 := by
  unfold offset; split
  · exact (eps_pos i).ne'
  · exact neg_ne_zero.mpr (eps_pos i).ne'

lemma offset_neg (l i) : offset (-l) i = -offset l i := by
  rcases lt_or_gt_of_ne l.ne with h|h <;>
    simp [offset,h,h.not_gt]

lemma offset_small (l) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in flt, offset l i ≤ d := by
  apply (large (∅, ⟨d,hd⟩)).mono
  intro i hi
  unfold offset; split
  · exact hi.2
  · cash [eps_pos i]

variable (T : Tripods S)

def angular (l : Line) (t : ℝ) (i : Index) :=
  (l.tilt T t).cut p (offset l i)

def lens : Stage K where
  S := S
  T := T
  A := Big A
  p := action p
  I := ∀ i, (row p i).J
  Tot := Total
  zero := total_zero
  add := total_add
  unique := total_unique
  right := total_right
  cell h _ _ := total_map h _
  slice j := lift (pr p j)
  slices x := by
    induction x using ind with | _ x =>
    exact ⟨fun i j => ((row p i).piece j).l (x i), fun _ => rfl,
      byRow (fun _ => ((row p _).total _).symm)⟩
  slice_tot h j := total_map h _
  slice_comm j F U hu := commute (fun i => ((row p i).piece (j i)).comm F U hu)
  slice_id j x := by
    induction x using ind
    simp only [apply]
    exact byRow (fun i => ((row p i).piece (j i)).idem _)
  decides j _ hc := split_decides p j hc

  high l t := lift (angular p T l t)
  high_tot h _ _ := total_map h _
  high_slice l t j := commute (fun i =>
    (((row p i).piece (j i)).commCut _ (offset_ne l i)).symm)
  high_cut l t _ h _ hc := commute (fun i => h.comm (offset_ne l i) hc)
  high_high h t u := commute (fun i =>
    (h.tilt T t u).comm (offset_ne _ i) (offset_ne _ i))
  high_split l t x := by
    induction x using ind
    simp only [apply,plus]
    apply byRow
    intro i
    unfold angular
    rw [(l.flip T t).cut_eq p (offset_ne _ i),offset_neg,Normal.split _ _ (offset_ne l i)]
  high_bound l t x := by
    intro d hd hd'
    refine lift_bound _ _ hd' ((offset_small l hd).mono ?_) x
    intro i hi y
    exact ((l.tilt T t).below p (offset_ne l i) y).mono hi hd'

/-! ## Lifting stable subgroups -/

def seq (x : Index → A) : (lens p T).A := mk x

@[elab_as_elim]
lemma seq_ind {P : (lens p T).A → Prop} (x) (h : ∀ x, P (seq p T x)) : P x :=
  ind x h

def embed : A →ₐ[K] (lens p T).A where
  toFun x := seq p T (fun _ => x)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' c := by
    change mk (fun _ => algebraMap K A c) = mk (fun _ => c • (1:A))
    simp only [Algebra.smul_def,mul_one]

lemma embed_inj : Function.Injective (embed p T) :=
  fun _ _ h => (equal.mp h).exists.choose_spec

lemma embed_e (F : Frame S) (U : Set F.M) (x : A) :
    (lens p T).p.e F U (embed p T x) = embed p T (p.e F U x) := rfl

variable {V W Z : AddSubgroup A}

lemma stable_lift
    (f : Index → A →ₗ[K] A) (hf : ∀ i, ∀ y ∈ V, f i y ∈ V)
    {x : Big A} (hx : Germ.LiftPred (· ∈ V) x) :
    Germ.LiftPred (· ∈ V) (lift f x) := by
  induction x using ind
  simp only [apply,pred] at hx ⊢
  exact hx.mono (fun i => hf i _)


variable {p}

/-- Port of a stable subgroup. -/
def Stable.port (h : Stable p V) : (lens p T).Port where
  ok := Germ.LiftPred (· ∈ V)
  zero := (pred _ _).mpr (.of_forall (fun _ => V.zero_mem))
  addition := by
    change ∀ {x y : Big A}, _ → _ → Germ.LiftPred (· ∈ V) (x+y)
    intro x y
    induction x using ind; induction y using ind
    simp only [pred,plus]
    exact fun hx hy => (hx.and hy).mono (fun _ a => V.add_mem a.1 a.2)
  negative := by
    change ∀ {x : Big A}, _ → Germ.LiftPred (· ∈ V) (-x)
    intro x
    induction x using ind
    simp only [pred,minus]
    exact fun hx => hx.mono (fun _ a => V.neg_mem a)
  total := total_subgroup V
  slicing hx j := stable_lift (pr p j) (fun i => ((row p i).piece (j i)).mem V h) hx
  cutting := by
    intro x n hx _ c hc
    exact stable_lift (fun _ => n.cut p c) (fun _ => h _ _ (isCell_half _ hc)) hx

namespace Stable

variable (hV : Stable p V) (hW : Stable p W) (hZ : Stable p Z)

lemma port_all : (hV.port T).All :=
  fun l _ hx t => stable_lift (angular p T l t)
    (fun i => hV _ _ (isCell_half _ (offset_ne l i))) hx

lemma seq_iff {x : Index → A} : hV.port T (seq p T x) ↔ ∀ᶠ i in flt, x i ∈ V := Iff.rfl

lemma embed_iff {x} : hV.port T (embed p T x) ↔ x ∈ V := eventually_const


lemma mono (e : V ≤ W) : hV.port T ≤ hW.port T := by
  intro x
  induction x using seq_ind
  rw [seq_iff,seq_iff]
  exact fun h => h.mono (fun _ a => e a)

lemma product (h : ∀ x ∈ V, ∀ y ∈ W, x*y ∈ Z) :
    (hV.port T).Product (hW.port T) (hZ.port T) := by
  intro x y
  induction x using seq_ind with | _ x =>
  induction y using seq_ind with | _ y =>
  rw [seq_iff,seq_iff]
  intro hx hy
  change hZ.port T (seq p T (fun i => x i * y i))
  rw [seq_iff]
  exact (hx.and hy).mono (fun _ a => h _ a.1 _ a.2)

lemma ideal (h : ∀ x ∈ V, ∀ y, x*y ∈ V) : (hV.port T).Ideal := by
  intro x hx y
  induction x using seq_ind with | _ x =>
  induction y using seq_ind with | _ y =>
  change hV.port T (seq p T (fun i => x i * y i))
  rw [seq_iff] at hx ⊢
  exact hx.mono (fun _ a => h _ a _)

end Stable

lemma seq_smul (x) (c : K) :
    c • seq p T x = seq p T (fun i => c • x i) := rfl

lemma seq_sq (x) : (seq p T x)^2 = seq p T (fun i => (x i)^2) := by
  simp only [sq]; rfl

end Microscope

end OAI.NumberTheory.RankCircuits.Sharp

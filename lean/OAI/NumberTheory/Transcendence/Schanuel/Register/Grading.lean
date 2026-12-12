module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

@[expose] section hom

variable {α : Type} {n m : ℕ}

namespace Line

def low (h : m ≤ n) : Line n →+ Line m :=
  AddMonoidHom.prodMap (Bits.low h).toAddMonoidHom (Bits.low h).toAddMonoidHom

def high (h : m ≤ n) : Line m →+ Line n :=
  AddMonoidHom.prodMap (Bits.high h) (Bits.high h)

lemma low_apply (h : m ≤ n) (x : Line n) :
    low h x = (Bits.low h x.1, Bits.low h x.2) := rfl

lemma high_apply (h : m ≤ n) (x : Line m) :
    high h x = (Bits.high h x.1, Bits.high h x.2) := rfl

lemma chart_fst {a b} (e : n = a+b) (x : Line n) :
    (chart a b e x).1 = low (by omega) x := rfl

lemma chart_incl {a b} (e : n = a+b) (x : Line b) :
    (chart a b e).symm (0,x) = high (by omega) x := by
  change ((Bits.chart a b e).symm (0,x.1), (Bits.chart a b e).symm (0,x.2)) = _
  simp [Bits.chart_symm_apply,high_apply]

lemma low_self (x : Line n) : low le_rfl x = x := by simp [low_apply]

lemma high_self (x : Line n) : high le_rfl x = x := by simp [high_apply]

lemma low_low {p} (h : m ≤ n) (k : p ≤ m) (x : Line n) :
    low k (low h x) = low (k.trans h) x := by simp [low_apply]

lemma high_high {p} (h : m ≤ n) (k : p ≤ m) (x : Line p) :
    high h (high k x) = high (k.trans h) x := by simp [high_apply]

lemma low_bar (h : m ≤ n) (x : Line n) :
    low h (bar n x) = bar m (low h x) := by simp [low_apply,bar_apply]

lemma high_bar (h : m ≤ n) (x : Line m) :
    high h (bar m x) = bar n (high h x) := by simp [high_apply,bar_apply]

lemma cut_zero_eq_low (h : m ≤ n) (x : Line n) :
    cut 0 m x = low h x := by simp [cut, Bits.cut_zero_eq_low h, low_apply]

end Line

namespace ComplexDigits

def low (h : m ≤ n) : ComplexDigits n α →+ ComplexDigits m α :=
  AddMonoidHom.pi fun i => (Line.low h).comp (Pi.evalAddMonoidHom _ i)

def high (h : m ≤ n) : ComplexDigits m α →+ ComplexDigits n α :=
  AddMonoidHom.pi fun i => (Line.high h).comp (Pi.evalAddMonoidHom _ i)

lemma low_apply (h : m ≤ n) (x : ComplexDigits n α) (i) : low h x i = Line.low h (x i) := rfl

lemma high_apply (h : m ≤ n) (x : ComplexDigits m α) (i) : high h x i = Line.high h (x i) := rfl

lemma chart_fst {a b} (e : n = a+b) (x : ComplexDigits n α) :
    (chart a b e α x).1 = low (by omega) x := rfl

lemma chart_incl {a b} (e : n = a+b) (x : ComplexDigits b α) :
    (chart a b e α).symm (0,x) = high (by omega) x :=
  funext fun _ => Line.chart_incl e _

lemma low_self (x : ComplexDigits n α) : low le_rfl x = x :=
  funext fun _ => Line.low_self _

lemma high_self (x : ComplexDigits n α) : high le_rfl x = x :=
  funext fun _ => Line.high_self _

lemma low_low {p} (h : m ≤ n) (k : p ≤ m) (x : ComplexDigits n α) :
    low k (low h x) = low (k.trans h) x :=
  funext fun _ => Line.low_low h k _

lemma high_high {p} (h : m ≤ n) (k : p ≤ m) (x : ComplexDigits p α) :
    high h (high k x) = high (k.trans h) x :=
  funext fun _ => Line.high_high h k _

lemma low_bar (h : m ≤ n) (x : ComplexDigits n α) :
    low h (bar n α x) = bar m α (low h x) :=
  funext fun _ => Line.low_bar h _

lemma high_bar (h : m ≤ n) (x : ComplexDigits m α) :
    high h (bar m α x) = bar n α (high h x) :=
  funext fun _ => Line.high_bar h _

lemma cut_zero_eq_low (h : m ≤ n) (x : ComplexDigits n α) :
    cut 0 m x = low h x :=
  funext fun _ => Line.cut_zero_eq_low h _

end ComplexDigits

end hom

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {n m : ι → ℕ} {α : Type} [Finite α]

namespace Register

open Classical

variable {a b : ι → ℕ}

@[expose] def bitsChart (α : Type) (e : n = a + b) :=
  fun i => ComplexDigits.chart (a i) (b i) (n := n i) (congrFun e i) α

omit [StateSpace.Facts] [Finite α] in
lemma tile_bitsChart (e : n = a + b) : Tile (bitsChart α e) :=
  fun _ => ComplexDigits.goodChart ..

omit [StateSpace.Facts] in
lemma eq_add_sub_bits (h : m ≤ n) : n = m + (n - m) :=
  funext fun i => (Nat.add_sub_of_le (h i)).symm

omit [StateSpace.Facts] in
lemma eq_sub_add_bits (h : m ≤ n) : n = n - m + m :=
  (eq_add_sub_bits h).trans (add_comm ..)

/-- Low-bit quotient. Only specified for `m ≤ n`. -/
def lowBits (m : ι → ℕ) (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState B (fun i => ComplexDigits (m i) α) :=
  if h : m ≤ n then x.gradeQuotient (bitsChart α (eq_add_sub_bits h))
  else LimitState.anchor B _ 0

/-- High-bit kernel. Only specified for `m ≤ n`. -/
def highBits (m : ι → ℕ) (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState B (fun i => ComplexDigits (m i) α) :=
  if h : m ≤ n then x.gradeKernel (bitsChart α (eq_sub_add_bits h))
  else LimitState.anchor B _ 0

-- To protect clients outside this file from depending on implementation
-- choices we rely below on the exact grade lemmas.

lemma lowBits_eq_gradeQuotient (e : n = a + b) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    lowBits a x = x.gradeQuotient (bitsChart α e) := by
  have h : a ≤ n := by rw [e]; exact le_self_add
  obtain rfl : n - a = b := by rw [e]; ext; simp
  exact dite_eq_left h

lemma highBits_eq_gradeKernel (e : n = a + b) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    highBits b x = x.gradeKernel (bitsChart α e) := by
  have h : b ≤ n := by rw [e]; exact le_add_self
  obtain rfl : n - b = a := by rw [e]; ext; simp
  exact dite_eq_left h

lemma length_bits (e : n = a + b) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits a x).length + (highBits b x).length = x.length := by
  rw [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact LimitState.length_grade (tile_bitsChart _) _

lemma D_bits (e : n = a + b) (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits a x).D (lowBits a y) + (highBits b x).D (highBits b y) ≤ x.D y := by
  simp only [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact LimitState.D_grade (tile_bitsChart _) _ _

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

section
variable (h : m ≤ n)
include h

lemma lowBits_grade (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    lowBits m x = x.gradeQuotient (bitsChart α (eq_add_sub_bits h)) :=
  lowBits_eq_gradeQuotient _ x

lemma highBits_grade (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    highBits m x = x.gradeKernel (bitsChart α (eq_sub_add_bits h)) :=
  highBits_eq_gradeKernel _ x

lemma lowBits_inf (x y : LimitState B (fun i => ComplexDigits (n i) α)) : lowBits m (x ⊓ y) = lowBits m x ⊓ lowBits m y := by
  simp only [lowBits_grade h]
  exact LimitState.gradeQuotient_inf (tile_bitsChart _) _ _

lemma D_lowBits (x y : LimitState B (fun i => ComplexDigits (n i) α)) : (lowBits m x).D (lowBits m y) ≤ x.D y := by
  simp only [lowBits_grade h]
  exact LimitState.D_gradeQuotient (tile_bitsChart _) _ _

lemma lowBits_mono : Monotone (lowBits m : LimitState B (fun i => ComplexDigits (n i) α) → _) := by
  intro x y le
  simp only [lowBits_grade h]
  exact LimitState.gradeQuotient_mono (tile_bitsChart _) le

lemma lowBits_anchor (t : ℝ) :
    lowBits m (LimitState.anchor B _ t : LimitState B (fun i => ComplexDigits (n i) α)) = LimitState.anchor B _ t := by
  rw [lowBits_grade h]
  exact LimitState.gradeQuotient_anchor _ (tile_bitsChart _) _

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState.Band.lowBits {l u} {x : LimitState B (fun i => ComplexDigits (n i) α)}
    (hx : x.Band l u) : (lowBits m x).Band l u := by
  rw [lowBits_grade h]
  exact hx.gradeQuotient (tile_bitsChart _)

lemma highBits_sup (x y : LimitState B (fun i => ComplexDigits (n i) α)) : highBits m (x ⊔ y) = highBits m x ⊔ highBits m y := by
  simp only [highBits_grade h]
  exact LimitState.gradeKernel_sup (tile_bitsChart _) _ _

lemma D_highBits (x y : LimitState B (fun i => ComplexDigits (n i) α)) : (highBits m x).D (highBits m y) ≤ x.D y := by
  simp only [highBits_grade h]
  exact LimitState.D_gradeKernel (tile_bitsChart _) _ _

lemma highBits_mono : Monotone (highBits m : LimitState B (fun i => ComplexDigits (n i) α) → _) := by
  intro x y le
  simp only [highBits_grade h]
  exact LimitState.gradeKernel_mono (tile_bitsChart _) le

lemma highBits_anchor (t : ℝ) :
    highBits m (LimitState.anchor B _ t : LimitState B (fun i => ComplexDigits (n i) α)) = LimitState.anchor B _ t := by
  rw [highBits_grade h]
  exact LimitState.gradeKernel_anchor _ (tile_bitsChart _) _

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState.Band.highBits {l u} {x : LimitState B (fun i => ComplexDigits (n i) α)}
    (hx : x.Band l u) : (highBits m x).Band l u := by
  rw [highBits_grade h]
  exact hx.gradeKernel (tile_bitsChart _)

lemma map_lowBits {f : ∀ i, ComplexDigits (m i) α → Y i} {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B Y} :
    LimitState.Map f (lowBits m x) y ↔ LimitState.Map (fun i t => f i (ComplexDigits.low (h i) t)) x y := by
  rw [lowBits_grade h]
  exact LimitState.map_gradeQuotient (tile_bitsChart _)

lemma map_highBits {f : ∀ i, Y i → ComplexDigits (m i) α} {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B Y} :
    LimitState.Map f y (highBits m x) ↔ LimitState.Map (fun i t => ComplexDigits.high (h i) (f i t)) y x := by
  rw [highBits_grade h, LimitState.map_gradeKernel (tile_bitsChart _)]
  simp only [bitsChart,ComplexDigits.chart_incl]

lemma le_lowBits {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B (fun i => ComplexDigits (m i) α)} :
    y ≤ lowBits m x ↔ LimitState.Map (fun i => ComplexDigits.low (h i)) x y :=
  LimitState.map_id_iff.symm.trans (map_lowBits h)

lemma highBits_le {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B (fun i => ComplexDigits (m i) α)} :
    highBits m x ≤ y ↔ LimitState.Map (fun i => ComplexDigits.high (h i)) y x :=
  LimitState.map_id_iff.symm.trans (map_highBits h)

lemma map_low (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState.Map (fun i => ComplexDigits.low (h i)) x (lowBits m x) :=
  (le_lowBits h).mp le_rfl

lemma map_high (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState.Map (fun i => ComplexDigits.high (h i)) (highBits m x) x :=
  (highBits_le h).mp le_rfl

end

@[simp] lemma lowBits_self (x : LimitState B (fun i => ComplexDigits (n i) α)) : lowBits n x = x := by
  apply eq_of_forall_le_iff; intro y
  rw [le_lowBits le_rfl, ← LimitState.map_id_iff]
  apply iff_of_eq
  congr 1
  exact funext fun _ => funext ComplexDigits.low_self

@[simp] lemma highBits_self (x : LimitState B (fun i => ComplexDigits (n i) α)) : highBits n x = x := by
  apply eq_of_forall_ge_iff; intro y
  rw [highBits_le le_rfl, ← LimitState.map_id_iff]
  apply iff_of_eq
  congr 1
  exact funext fun _ => funext ComplexDigits.high_self

variable {p : ι → ℕ}

lemma lowBits_lowBits (h : m ≤ n) (k : p ≤ m) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    lowBits p (lowBits m x) = lowBits p x := by
  apply eq_of_forall_le_iff; intro y
  rw [le_lowBits k, map_lowBits h, le_lowBits (k.trans h)]
  simp only [ComplexDigits.low_low]

lemma highBits_highBits (h : m ≤ n) (k : p ≤ m) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    highBits p (highBits m x) = highBits p x := by
  apply eq_of_forall_ge_iff; intro y
  rw [highBits_le k, map_highBits h, highBits_le (k.trans h)]
  simp only [ComplexDigits.high_high]
open Filter

lemma D_lowBits_congr (hm : m ≤ n) (hp : p ≤ n) (eq : m =ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits m x).D (lowBits m y) = (lowBits p x).D (lowBits p y) := by
  simp only [lowBits_grade hm,lowBits_grade hp]
  rw [← (x.represents.gradeQuotient (tile_bitsChart _)).D_eq (y.represents.gradeQuotient (tile_bitsChart _)),
    ← (x.represents.gradeQuotient (tile_bitsChart _)).D_eq (y.represents.gradeQuotient (tile_bitsChart _))]
  apply B.eval_congr
  filter_upwards [eq] with i hi
  let val (r : {r // r ≤ n i}) :=
    let c := ComplexDigits.chart r (n i-r) (Nat.add_sub_of_le r.2).symm α
    StateSpace.defect id (StateSpace.gradeQuotient c (y.rep i)) (StateSpace.gradeQuotient c (x.rep i))
  have aux := congrArg val (show (⟨m i,hm i⟩ : {r // r ≤ n i}) = ⟨p i,hp i⟩ from Subtype.ext hi)
  simp only [StateFamily.gradeQuotient,bitsChart,Pi.sub_apply]
  dsimp only [val] at aux
  exact aux

lemma D_lowBits_mono (hm : m ≤ n) (hp : p ≤ n) (h : m ≤ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits m x).D (lowBits m y) ≤ (lowBits p x).D (lowBits p y) := by
  have eq : m =ᶠ[B.U] m ⊓ p := h.mono fun _ le => (inf_eq_left.mpr le).symm
  rw [D_lowBits_congr hm (inf_le_right.trans hp) eq,
    ← lowBits_lowBits hp inf_le_right, ← lowBits_lowBits hp inf_le_right y]
  exact D_lowBits inf_le_right _ _

lemma D_highBits_congr (hm : m ≤ n) (hp : p ≤ n) (eq : m =ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (highBits m x).D (highBits m y) = (highBits p x).D (highBits p y) := by
  simp only [highBits_grade hm,highBits_grade hp]
  rw [← (x.represents.gradeKernel (tile_bitsChart _)).D_eq (y.represents.gradeKernel (tile_bitsChart _)),
    ← (x.represents.gradeKernel (tile_bitsChart _)).D_eq (y.represents.gradeKernel (tile_bitsChart _))]
  apply B.eval_congr
  filter_upwards [eq] with i hi
  let val (r : {r // r ≤ n i}) :=
    let c := ComplexDigits.chart (n i - r) r (Nat.sub_add_cancel r.2).symm α
    StateSpace.defect id (StateSpace.gradeKernel c (y.rep i)) (StateSpace.gradeKernel c (x.rep i))
  have aux := congrArg val (show (⟨m i,hm i⟩ : {r // r ≤ n i}) = ⟨p i,hp i⟩ from Subtype.ext hi)
  simp only [StateFamily.gradeKernel,bitsChart,Pi.sub_apply]
  dsimp only [val] at aux
  exact aux

lemma D_highBits_mono (hm : m ≤ n) (hp : p ≤ n) (h : m ≤ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (highBits m x).D (highBits m y) ≤ (highBits p x).D (highBits p y) := by
  have eq : m =ᶠ[B.U] m ⊓ p := h.mono fun _ le => (inf_eq_left.mpr le).symm
  rw [D_highBits_congr hm (inf_le_right.trans hp) eq,
    ← highBits_highBits hp inf_le_right, ← highBits_highBits hp inf_le_right y]
  exact D_highBits inf_le_right _ _

end Register

namespace Growth.LimitState

open Register

variable {r s : ι → ℕ} {β : Type} [Finite β]
variable {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B (fun i => ComplexDigits (r i) β)}
variable {f : ∀ i, ComplexDigits (n i) α → ComplexDigits (r i) β} {g : ∀ i, ComplexDigits (m i) α → ComplexDigits (s i) β}

lemma Map.lowBits (hf : Map f x y) (hm : m ≤ n) (hs : s ≤ r)
    (hne : B.Near (fun i a => ComplexDigits.low (hs i) (f i a))
      (fun i a => g i (ComplexDigits.low (hm i) a))) :
    Map g (lowBits m x) (lowBits s y) :=
  (map_lowBits hm).mpr (((map_low hs y).comp hf).of_near hne)

lemma Map.highBits (hf : Map f x y) (hm : m ≤ n) (hs : s ≤ r)
    (hne : B.Near (fun i a => f i (ComplexDigits.high (hm i) a))
      (fun i a => ComplexDigits.high (hs i) (g i a))) :
    Map g (highBits m x) (highBits s y) :=
  (map_highBits hs).mpr ((hf.comp (map_high hm x)).of_near hne)

end Growth.LimitState

end OAI.NumberTheory.Transcendence.Schanuel

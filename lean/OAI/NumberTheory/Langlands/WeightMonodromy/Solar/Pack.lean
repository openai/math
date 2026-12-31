module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Harvest
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw
import OAI.NumberTheory.Langlands.Tile
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Joint

/-!
# Tiling local receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

variable {R V : Type} [CommRing R] {A : Lab finiteKit}

abbrev drum (A : Lab finiteKit) := register (replica A)

/-- Source-ring version of `tile`. -/
def pack (A : Lab finiteKit) (i : Index) (x : Sheet Space (A → R)) :
    Sheet Space ((drum A).Raw i.n → R) :=
  ∏ j : Fin i.N, x.map (fun v z => v ((slotCode A i.n).symm z j))

lemma burn_pack (A : Lab finiteKit) (P : Port R) (t : P.T.Tag) (i : Index)
    (x : Sheet Space (A → R)) :
    P.burn t (pack A i x) = tile A i.n (P.burn t x) := by
  let e : ((drum A).Raw i.n → R) →+* ((drum A).Raw i.n → P.K) :=
    RingHom.pi (fun l => (P.cast t).comp (Pi.evalRingHom _ l))
  change (pack ..).map e = _
  rw [pack, Sheet.map_prod_hom]
  simp only [tile, Port.burn, Sheet.map_map]
  rfl

lemma Outpost.pack (A : Lab finiteKit) {i : Index} {U S t}
    {x : Sheet Space (A → R)} (h : Outpost i U S t x) :
    Outpost i U S t (pack A i x) := by
  have hs : (Solar.pack A i x).support ⊆ x.support :=
    Sheet.support_prod _ _ (by simp)
  exact fun z hz => h _ (hs hz)

lemma Stamp.pack (A : Lab finiteKit) (i : Index) {m : RingSeminorm R} (hm : m 1 ≤ 1)
    {r} {x y : Sheet Space (A → R)} (h : Stamp r (peak m) x y 1) :
    Stamp r (peak m) (pack A i x) (pack A i y) 1 := by
  rw [← one_pow (Fintype.card (Fin i.N))]
  apply Stamp.prod_pow (le_trans (peak_one _).le hm)
  intro j
  exact h.pull _

private lemma prod_shift {ι D : Type} [CommMonoid D]
    (s : Finset ι) (x : ι → Sheet Space D) (c : ℝ) :
    ∏ i ∈ s, (x i).shift c = (∏ i ∈ s, x i).shift (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, Sheet.shift_mul, Sheet.mul_shift,
        Sheet.shift_shift]

variable {K : Type} [Field K]

lemma tile_shift (A : Lab finiteKit) (n) (x : Sheet Space (A → K)) (c : ℝ) :
    tile A n (x.shift c) = (tile A n x).shift (reps n * c) := by
  simp_rw [tile, Sheet.map_shift, prod_shift, Finset.card_univ, Fintype.card_fin]

lemma tile_last (A : Lab finiteKit) (n) (x : Sheet Space (A → K)) (L : ℝ) :
    tile A n (last L x) = last L (tile A n x) := by
  rw [last, last, tile_shift, tile_place, log_slot]
  congr 1
  ring

variable {p : Price Space K}

lemma Boost.prod {D ι : Type} [CommRing D] [Algebra K D]
    {s : Finset ι} {x y : ι → Sheet Space D} {c : ι → ℝ}
    (h : ∀ i ∈ s, Boost p (x i) (y i) (c i)) :
    Boost p (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty]
      exact Boost.refl _ _
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).mul
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Boost.tile (A : Lab finiteKit) (n)
    {x y : Sheet Space (A → K)} {c : ℝ} (h : Boost p x y c) :
    Boost p (tile A n x) (tile A n y) (reps n * c) := by
  rw [show reps n * c = ∑ _i : Fin (reps n), c by simp]
  exact Boost.prod (fun j _ => h.pull (fun z => (slotCode A n).symm z j))

lemma rev_tile [SheetAPI] {τ} (hp : p.Law τ) (A : Lab finiteKit) [Fintype A] (n)
    (x y : Sheet Space (A → K)) (d) :
    rev p d (tile A n x) (tile A n y) = reps n * rev p d x y := by
  rw [rev, rev, connect_tile, hp.sheet.finset_prod, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, EReal.nsmul_eq_mul, log_slot]
  rw [← EReal.coe_natCast, EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr (by positivity)) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_left_comm d]

def tickets (A : Lab finiteKit) (f : ℝ → Index → Sheet Space (A → R)) (l : ℝ) :
    Ticket R (drum A) where
  dn i := pack A i (f l i)
  up i := pack A i (f l i)

variable [SheetAPI] [Fintype A]

lemma sales_pack (P : Port R) (f : ℝ → Index → Sheet Space (A → R)) (l u : ℝ)
    {t} (ht : 0 < t) (i : Index) (w : P.T.Sample i)
    (r : Sheet Space (A → R)) {c : ℝ}
    (h : rev (P.T.p i w) (u*(i.s*t)) (P.burn (P.T.tag i w) (f l i))
      (P.burn (P.T.tag i w) r) ≤ ↑(c / (i.s*t))) :
    P.sales t u ((tickets A f l).play P) i w (pack A i r) ≤ ↑c := by
  rw [Port.sales, income, earn]
  simp only [Ticket.play, tickets, burn_pack]
  rw [rev_tile (P.T.law i w).toLaw, mul_left_comm i.s, ← mul_assoc, ← EReal.coe_natCast,
    ← EReal.coe_mul, show (reps i.n : ℝ) = i.s ^ 2 from i.cast_N]
  have := i.s_pos
  rw [show t / i.s * i.s ^ 2 = i.s*t by field_simp]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← EReal.coe_mul, mul_div_cancel₀ _ (by positivity)]

lemma receipt_pack (O : Office R V) (f : ℝ → Index → Sheet Space (A → R))
    {v l U S t ε fee : ℝ} {i : Index} {r p : Sheet Space (A → R)}
    (ht : 0 < t) (hv : 0 ≤ v) (hl : 0 < l)
    (zero : ∀ j, (tickets A f 0).play (O j) = 0)
    (stamp : Stamp (O.mass*i.b) (peak O.house) r p 1)
    (post : Outpost i U S t r)
    (boost : ∀ w, Boost (O.star.T.p i w)
      (last (S*(i.s*t)) (O.star.burn (O.star.T.tag i w) (f S i)))
      (O.star.burn (O.star.T.tag i w) p)
      ((S*v/2 + fee / O.mass + ε)/(i.s*t)))
    (sales : ∀ (u k : ℝ), ((u = 0 ∧ k = l) ∨ (u = U ∧ k = l) ∨ (u = U+1 ∧ k = 0)) →
      ∀ j w, rev ((O j).T.p i w) (u * (i.s*t))
        ((O j).burn ((O j).T.tag i w) (f k i)) ((O j).burn ((O j).T.tag i w) r) ≤
        ↑(((u/2-k)*v+ε)/(i.s*t))) :
    Receipt O (tickets A f) v fee l U ε S t i (pack A i r) (pack A i p) where
  stamp := stamp.pack A i O.one
  post := post.pack A
  boost w := by
    simp only [Ticket.play, tickets, burn_pack]
    rw [← tile_last, mul_left_comm i.s]
    apply ((boost w).tile A _).mono
    rw [show (reps i.n : ℝ) = i.s ^ 2 from i.cast_N]
    have := i.s_pos
    apply le_of_eq
    field_simp
  far j w := by
    simpa only [zero_div, zero_sub] using sales_pack _ f _ _ ht i w r
      (sales 0 l (.inl ⟨rfl,rfl⟩) j w)
  near j w := by
    refine (sales_pack _ f _ _ ht i w r (sales U l (.inr (.inl ⟨rfl,rfl⟩)) j w)).trans ?_
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  origin j w := by
    rw [← zero]
    refine (sales_pack _ f _ _ ht i w r (sales _ _ (.inr (.inr ⟨rfl,rfl⟩)) j w)).trans ?_
    exact EReal.coe_le_coe_iff.mpr (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

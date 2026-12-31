module

public import OAI.NumberTheory.Langlands.OC.MatExtra
public import OAI.NumberTheory.Langlands.LField.Basic
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Representatives of ordinary divisors

For Paper 1 Definition `amb:ordinary`, item 1. Coordinates are
logarithmic and **normalized** (already divided by `K`).
We require finite support and the value-group condition (at finite places)
on an ultrafilter-large set. Equivalently one can use families satisfying
them at all indices (fill with zero). No value-group condition at infinity
since the value group of the completion there is unrestricted.

# Ordinary divisors

For Paper 1 Definition `amb:ordinary`, item 1.

Implementation: identify the quotient by limiting L¹ distance zero with a space
of functionals on *varying* subsets of the place set, integrating representatives
over such subsets. Comparing evaluations gives the order. Lattice operations
are elementary: partition into two varying subsets according to which of the
compared vectors is larger. See also `Divisor.DivisorBasic`.

# Single-place divisors and pullback

For Paper 1 Definition `amb:ordinary`, item 1.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


namespace Divisor

abbrev Point (F : LField) := Place F → ℝ

variable {F : LField}

/-- Weighted sum over the places. -/
@[expose] def total (a : Point F) : ℝ := ∑' v, v.weight * a v

structure Raster (n : ℕ) (a : Point F) : Prop where
  finite : (Function.support a).Finite
  values (v : FinPlace F) : ∃ x : F, v.toPlace.abv x = Real.exp (a v * n)

lemma total_summable {a : Point F} (ha : (Function.support a).Finite) :
    Summable (fun v => v.weight * a v) :=
  summable_of_hasFiniteSupport (ha.subset (Function.support_mul_subset_right _ _))

lemma total_zero : total (0 : Point F) = 0 := by simp [total]

lemma total_add {a b : Point F} (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) :
    total (a + b) = total a + total b := by
  simp only [total, Pi.add_apply, mul_add]
  exact (total_summable ha).tsum_add (total_summable hb)

lemma total_neg (a : Point F) : total (-a) = -total a := by
  simp [total, tsum_neg]

lemma total_mono {a b : Point F} (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) (h : a ≤ b) :
    total a ≤ total b :=
  (total_summable ha).tsum_le_tsum
    (fun v ↦ mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) (total_summable hb)

namespace Raster

variable {n : ℕ} {a b c : Point F}

lemma zero : Raster n (0 : Point F) :=
  ⟨by simp, fun v ↦ ⟨1, by simp⟩⟩

lemma add (ha : Raster n a) (hb : Raster n b) : Raster n (a + b) := by
  refine ⟨(ha.finite.union hb.finite).subset (Function.support_add ..), fun v ↦ ?_⟩
  obtain ⟨x,hx⟩ := ha.values v
  obtain ⟨y,hy⟩ := hb.values v
  exact ⟨x*y, by rw [map_mul, hx, hy, Pi.add_apply, add_mul, Real.exp_add]⟩

lemma neg (ha : Raster n a) : Raster n (-a) := by
  refine ⟨by simpa using ha.finite, fun v ↦ ?_⟩
  obtain ⟨x,hx⟩ := ha.values v
  exact ⟨x⁻¹, by rw [map_inv₀, hx, Pi.neg_apply, neg_mul, Real.exp_neg]⟩

lemma either (ha : Raster n a) (hb : Raster n b)
    (h : ∀ v, c v = a v ∨ c v = b v) : Raster n c := by
  refine ⟨(ha.finite.union hb.finite).subset ?_, fun v ↦ ?_⟩
  · intro v hv
    change c v ≠ 0 at hv
    rcases h v with e|e <;> rw [e] at hv
    · exact .inl hv
    · exact .inr hv
  · rcases h v with e|e <;> rw [e]
    · exact ha.values v
    · exact hb.values v

lemma sup (ha : Raster n a) (hb : Raster n b) : Raster n (a ⊔ b) :=
  ha.either hb fun _ ↦ max_choice ..

lemma abs (ha : Raster n a) : Raster n |a| := ha.sup ha.neg

lemma indicator (ha : Raster n a) (A : Set (Place F)) : Raster n (A.indicator a) :=
  ha.either zero fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]

lemma abs_total (ha : Raster n a) : |total a| ≤ total |a| := by
  rw [abs_le, neg_le, ← total_neg]
  exact ⟨total_mono ha.neg.finite ha.abs.finite (neg_le_abs _),
         total_mono ha.finite ha.abs.finite (le_abs_self _)⟩

lemma total_abs_add_le (ha : Raster n a) (hb : Raster n b) :
    total |a + b| ≤ total |a| + total |b| := by
  rw [← total_add ha.abs.finite hb.abs.finite]
  exact total_mono (ha.add hb).abs.finite (ha.abs.add hb.abs).finite (abs_add_le ..)

end Raster

abbrev Raw (s : Scale) (F : LField) := s.ι → Point F

variable {s : Scale}

structure Valid (d : Raw s F) : Prop where
  raster : ∀ᶠ i in s.U, Raster (s.K i) (d i)
  bound : ∃ C : ℝ, ∀ᶠ i in s.U, total |d i| ≤ C

namespace Valid

variable {d e f : Raw s F}

lemma zero : Valid (0 : Raw s F) := by
  refine ⟨.of_forall fun _ ↦ .zero, 0, .of_forall fun _ ↦ ?_⟩
  simp [total_zero]

lemma congr (hd : Valid d) (h : ∀ᶠ i in s.U, d i = e i) : Valid e := by
  obtain ⟨hr,C,hC⟩ := hd
  exact ⟨(hr.and h).mono fun i hi ↦ hi.2 ▸ hi.1, C,
    (hC.and h).mono fun i hi ↦ hi.2 ▸ hi.1⟩

lemma neg (hd : Valid d) : Valid (-d) :=
  ⟨hd.raster.mono fun _ h ↦ h.neg, by simpa using hd.bound⟩

lemma add (hd : Valid d) (he : Valid e) : Valid (d + e) := by
  obtain ⟨hr,C,hC⟩ := hd
  obtain ⟨hs,D,hD⟩ := he
  refine ⟨hr.mp <| hs.mono fun i hs hr ↦ hr.add hs, C + D, ?_⟩
  filter_upwards [hr,hs,hC,hD] with i a b c d
  exact (a.total_abs_add_le b).trans (add_le_add c d)

lemma either (hd : Valid d) (he : Valid e)
    (h : ∀ᶠ i in s.U, ∀ v, f i v = d i v ∨ f i v = e i v) : Valid f := by
  obtain ⟨hr,C,hC⟩ := hd
  obtain ⟨hs,D,hD⟩ := he
  constructor
  · filter_upwards [hr,hs,h] with i a b h
    exact a.either b h
  · refine ⟨C+D, ?_⟩
    filter_upwards [hr,hs,h,hC,hD] with i a b h c c'
    apply le_trans _ (add_le_add c c')
    rw [← total_add a.abs.finite b.abs.finite]
    refine total_mono (a.either b h).abs.finite (a.abs.add b.abs).finite (fun v ↦ ?_)
    change |f i v| ≤ |d i v| + |e i v|
    rcases h v with g|g <;> rw [g] <;> simp

lemma sup (hd : Valid d) (he : Valid e) : Valid (d ⊔ e) :=
  hd.either he (.of_forall fun _ _ ↦ max_choice ..)

lemma inf (hd : Valid d) (he : Valid e) : Valid (d ⊓ e) :=
  hd.either he (.of_forall fun _ _ ↦ min_choice ..)

lemma indicator (hd : Valid d) (A : s.ι → Set (Place F)) :
    Valid (s := s) (fun i ↦ (A i).indicator (d i)) :=
  hd.either zero (.of_forall fun i v ↦ by by_cases hv : v ∈ A i <;> simp [hv])

lemma tendsto_total (hd : Valid d) :
    Tendsto (fun i ↦ total (d i)) s.U (𝓝 (s.lim fun i ↦ total (d i))) := by
  obtain ⟨hr,C,hC⟩ := hd
  apply s.tendsto_lim
  exact ⟨C, (hr.and hC).mono fun _ h ↦ h.1.abs_total.trans h.2⟩

end Valid
end Divisor
end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


open Divisor

/-- A divisor over a fixed number field, at a given coordinate scale. -/
@[ext]
structure Divisor (s : Scale) (F : LField) where
  eval : (s.ι → Set (Place F)) → ℝ
  raw : ∃ d : Raw s F, Valid d ∧ ∀ A, Tendsto (fun i ↦ total ((A i).indicator (d i))) s.U
    (𝓝 (eval A))

namespace Divisor

variable {s : Scale} {F : LField}

@[expose] def deg (m : Divisor s F) : ℝ := m.eval (fun _ ↦ Set.univ)

/-- Limiting coefficient at one fixed place. -/
@[expose] def coeff (m : Divisor s F) (v : Place F) : ℝ :=
  m.eval (fun _ ↦ {v}) / v.weight

structure Rep (m : Divisor s F) (d : Raw s F) : Prop where
  valid : Valid d
  tendsto (A : s.ι → Set (Place F)) :
    Tendsto (fun i ↦ total ((A i).indicator (d i))) s.U (𝓝 (m.eval A))

def rep (m : Divisor s F) : Raw s F := m.raw.choose

lemma isRep (m : Divisor s F) : Rep m m.rep :=
  ⟨m.raw.choose_spec.1, m.raw.choose_spec.2⟩

private def mkOf (d : Raw s F) (hd : Valid d) : Divisor s F where
  eval A := s.lim fun i ↦ total ((A i).indicator (d i))
  raw := ⟨d,hd,fun A ↦ (hd.indicator A).tendsto_total⟩

open Classical in
/-- Divisor represented by `d`, or zero if invalid. -/
def of (d : Raw s F) : Divisor s F :=
  if h : Valid d then mkOf d h else mkOf 0 .zero

variable {d e : Raw s F} {m n : Divisor s F}

lemma Valid.isRep (hd : Valid d) : Rep (of d) d := by
  rw [of, dite_eq_left hd]
  exact ⟨hd, fun A ↦ (hd.indicator A).tendsto_total⟩

lemma Rep.unique (hm : Rep m d) (hn : Rep n d) : m = n :=
  Divisor.ext (funext fun A ↦ tendsto_nhds_unique (hm.tendsto A) (hn.tendsto A))

lemma Rep.of_eq (hm : Rep m d) : of d = m :=
  hm.valid.isRep.unique hm

lemma Rep.congr (hm : Rep m d) (h : ∀ᶠ i in s.U, d i = e i) : Rep m e :=
  ⟨hm.valid.congr h, fun A ↦ (hm.tendsto A).congr' <| h.mono fun _ he ↦ by rw [he]⟩

instance : PartialOrder (Divisor s F) := PartialOrder.lift eval (fun _ _ ↦ Divisor.ext)

lemma le_iff : m ≤ n ↔ ∀ A, m.eval A ≤ n.eval A := Iff.rfl

lemma Rep.le (hm : Rep m d) (hn : Rep n e) (h : ∀ᶠ i in s.U, d i ≤ e i) :
    m ≤ n := by
  intro A
  apply le_of_tendsto_of_tendsto (hm.tendsto A) (hn.tendsto A)
  filter_upwards [hm.valid.raster, hn.valid.raster, h] with i hd he hi
  refine total_mono (hd.indicator _).finite (he.indicator _).finite (fun v ↦ ?_)
  by_cases hv : v ∈ A i
  · simpa [hv] using hi v
  · simp [hv]

instance : Zero (Divisor s F) := ⟨of 0⟩

lemma Rep.zero : Rep (0 : Divisor s F) 0 := Valid.zero.isRep

lemma eval_zero (A) : (0 : Divisor s F).eval A = 0 := by
  apply tendsto_nhds_unique (Rep.zero.tendsto A)
  simp [total_zero]

lemma tendsto_eval_add (hm : Rep m d) (hn : Rep n e) (A : s.ι → Set (Place F)) :
    Tendsto (fun i ↦ total ((A i).indicator ((d+e) i))) s.U (𝓝 (m.eval A + n.eval A)) := by
  apply ((hm.tendsto A).add (hn.tendsto A)).congr'
  filter_upwards [hm.valid.raster, hn.valid.raster] with i hd he
  rw [Pi.add_apply, Set.indicator_add']
  exact (total_add (hd.indicator _).finite (he.indicator _).finite).symm

instance : Add (Divisor s F) where
  add m n := ⟨m.eval + n.eval, _, m.isRep.valid.add n.isRep.valid, tendsto_eval_add m.isRep n.isRep⟩

lemma Rep.add (hm : Rep m d) (hn : Rep n e) : Rep (m + n) (d + e) :=
  ⟨hm.valid.add hn.valid, tendsto_eval_add hm hn⟩

lemma eval_add (m n : Divisor s F) (A) : (m + n).eval A = m.eval A + n.eval A := rfl

lemma tendsto_eval_neg (hm : Rep m d) (A : s.ι → Set (Place F)) :
    Tendsto (fun i ↦ total ((A i).indicator ((-d) i))) s.U (𝓝 (- m.eval A)) := by
  simpa only [Pi.neg_apply, Set.indicator_neg', total_neg] using (hm.tendsto A).neg

instance : Neg (Divisor s F) where
  neg m := ⟨-m.eval, _, m.isRep.valid.neg, tendsto_eval_neg m.isRep⟩

lemma Rep.neg (hm : Rep m d) : Rep (-m) (-d) :=
  ⟨hm.valid.neg, tendsto_eval_neg hm⟩

lemma eval_neg (m : Divisor s F) (A) : (-m).eval A = -m.eval A := rfl

instance : AddCommGroup (Divisor s F) where
  zero_add _ := by ext; simp [eval_add, eval_zero]
  add_zero _ := by ext; simp [eval_add, eval_zero]
  add_assoc _ _ _ := by ext; simp [eval_add, add_assoc]
  add_comm _ _ := by ext; rw [eval_add, eval_add, add_comm]
  neg_add_cancel _ := by ext; simp [eval_add, eval_neg, eval_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : IsOrderedAddMonoid (Divisor s F) where
  add_le_add_left _ _ h _ A := add_le_add_left (h A) _

/-- Splitting evaluations: if the third representative is obtained from
either the first or the second according to the varying set `S`. -/
lemma Rep.split {p : Divisor s F} {f : Raw s F} (hp : Rep p f)
    (hm : Rep m d) (hn : Rep n e) (S : s.ι → Set (Place F))
    (h : ∀ᶠ i in s.U, (∀ v ∈ S i, f i v = d i v) ∧ ∀ v ∉ S i, f i v = e i v)
    (A : s.ι → Set (Place F)) :
    p.eval A = m.eval (fun i ↦ A i ∩ S i) + n.eval (fun i ↦ A i \ S i) := by
  apply tendsto_nhds_unique (hp.tendsto _)
  apply ((hm.tendsto _).add (hn.tendsto _)).congr'
  filter_upwards [hm.valid.raster, hn.valid.raster, h] with i hd he hi
  rw [← total_add (hd.indicator _).finite (he.indicator _).finite]
  congr 1
  funext v
  by_cases ha : v ∈ A i
  · by_cases hs : v ∈ S i
    · simp [Set.indicator, ha, hs, hi.1 v hs]
    · simp [Set.indicator, ha, hs, hi.2 v hs]
  · simp [Set.indicator, ha]

lemma eval_split (m : Divisor s F) (A S : s.ι → Set (Place F)) :
    m.eval A = m.eval (fun i ↦ A i ∩ S i) + m.eval (fun i ↦ A i \ S i) :=
  m.isRep.split m.isRep m.isRep S (.of_forall <| by simp) A

lemma of_sup_le (hm : Rep m d) (hn : Rep n e) {p : Divisor s F} :
    of (d ⊔ e) ≤ p ↔ m ≤ p ∧ n ≤ p := by
  have hd := (hm.valid.sup hn.valid).isRep
  constructor
  · exact fun h ↦ ⟨(hm.le hd (.of_forall fun _ ↦ le_sup_left)).trans h,
      (hn.le hd (.of_forall fun _ ↦ le_sup_right)).trans h⟩
  rintro ⟨h1,h2⟩ A
  let S (i : s.ι) := {v | e i v ≤ d i v}
  rw [hd.split hm hn S, p.eval_split A S]
  · exact add_le_add (h1 _) (h2 _)
  · exact .of_forall fun i ↦ ⟨fun _ h ↦ max_eq_left h, fun _ h ↦ max_eq_right (le_of_not_ge h)⟩

instance : SemilatticeSup (Divisor s F) where
  sup m n := of (m.rep ⊔ n.rep)
  le_sup_left m n := ((of_sup_le m.isRep n.isRep).mp le_rfl).1
  le_sup_right m n := ((of_sup_le m.isRep n.isRep).mp le_rfl).2
  sup_le m n _ h k := (of_sup_le m.isRep n.isRep).mpr ⟨h,k⟩

lemma Rep.sup (hm : Rep m d) (hn : Rep n e) : Rep (m ⊔ n) (d ⊔ e) := by
  have : m ⊔ n = of (d ⊔ e) :=
    eq_of_forall_ge_iff fun _ ↦ sup_le_iff.trans (of_sup_le hm hn).symm
  rw [this]
  exact (hm.valid.sup hn.valid).isRep

instance : Lattice (Divisor s F) where
  inf m n := -(-m ⊔ -n)
  inf_le_left _ _ := neg_le.mp le_sup_left
  inf_le_right _ _ := neg_le.mp le_sup_right
  le_inf _ _ _ h k := le_neg.mpr <| sup_le (neg_le_neg h) (neg_le_neg k)

lemma Rep.inf (hm : Rep m d) (hn : Rep n e) : Rep (m ⊓ n) (d ⊓ e) := by
  simpa only [neg_sup, neg_neg] using (hm.neg.sup hn.neg).neg

lemma Rep.sub (hm : Rep m d) (hn : Rep n e) : Rep (m - n) (d - e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hm.add hn.neg

end Divisor
end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


namespace Divisor

variable {F E : LField} {s : Scale}

/-- At a finite place, round the value upward to an available value group
element (within a constant divided by `n`). -/
@[expose] def ceil (v : Place F) (n : ℕ) (t : ℝ) : ℝ :=
  match v with
  | .infinite _ => t
  | .finite w =>
    let r := Real.log (w.toPlace.abv w.toPlace.exists_one_lt_abv.choose)
    (⌈(t * n) / r⌉ : ℤ) * r / n

open Classical in
@[expose] def singleRaw (s : Scale) (v : Place F) (t : ℝ) : Raw s F :=
  fun i w ↦ if w = v then ceil v (s.K i) t else 0

/-- Divisor supported on one fixed place with given limiting value. -/
@[expose] def single (s : Scale) (v : Place F) (t : ℝ) : Divisor s F :=
  of (singleRaw s v t)

/-- Pullback along a field extension. -/
@[expose] def map (m : Divisor s F) (f : F →+* E) : Divisor s E :=
  of fun i v ↦ m.rep i (v.restrict f)

abbrev pull (m : Divisor s F) (h : F ≤ E) : Divisor s E :=
  m.map (LField.incl h)

end Divisor
end OAI.NumberTheory.Langlands.OC

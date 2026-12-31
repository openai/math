module

public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
public import OAI.NumberTheory.Langlands.BT.Limit
import OAI.NumberTheory.Langlands.BT.LimitExists

/-!
# Constructing varying-row limits: row spaces and descent

First take the BT limit for one representative of each row,
and relate it to all representatives. Our descent lemma
makes it easy to lift operations with rank-metric estimates
(as well as boundedness in the ordinary metric).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.VLimit
open Filter Topology

universe v
variable {ι : Type v} {u : Ultrafilter ι}
  {C : ι → Ac.{v}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{v}} [Tensor D] [Rows D]
  {t : Bool} {R : Row.Limit u C D} {S : ∀ i, LMS (C i) t}
  {a b c : ∀ i, Row (C i)} {A B E : Row D}

variable (R S) in
structure Spaces where
  space : Row D → BT.Space.{v}
  row {a : _} {A : _} (ha : R.Rep a A) : BT.Limit u (fun i => S i (a i)) (space A)
  transfer {a b : _} {A : _} {ha : R.Rep a A} (hb : R.Rep b A) {x p} {y : ∀ i, S i (b i)}
      (hx : (row ha).Rep x p)
      (h : ∀ᶠ i in u, x i ≍ y i) : (row hb).Rep y p

namespace Spaces

/-! Changing row representatives. -/

private theorem exists_change (hab : ∀ᶠ i in u, a i = b i)
    (x : ∀ i, S i (a i)) : ∃ y : ∀ i, S i (b i), ∀ᶠ i in u, x i ≍ y i := by
  classical
  refine ⟨fun i => if h : a i = b i then cast (congrArg (S i) h) (x i) else 0, ?_⟩
  filter_upwards [hab] with i hi
  simpa only [dite_eq_left hi] using (cast_heq (congrArg (S i) hi) (x i)).symm

private theorem ae_scalar {x : ∀ i, S i (a i)} {y : ∀ i, S i (b i)}
    (hab : ∀ᶠ i in u, a i = b i) (h : ∀ᶠ i in u, x i ≍ y i) (f : ∀ i r, S i r → ℝ) :
    ∀ᶠ i in u, f i _ (x i) = f i _ (y i) := by
  filter_upwards [hab, h] with i hi hxy
  exact congrArg (fun z : Σ r, S i r => f i _ z.2)
    (show (⟨a i, x i⟩ : Σ r, S i r) = ⟨_, y i⟩ from Sigma.ext hi hxy)

private theorem ae_op (hab : ∀ᶠ i in u, a i = b i)
    {x x' : ∀ i, S i (a i)} {y y' : ∀ i, S i (b i)}
    (h : ∀ᶠ i in u, x i ≍ y i) (h' : ∀ᶠ i in u, x' i ≍ y' i)
    (f : ∀ i r, S i r → S i r → S i r) :
    ∀ᶠ i in u, f i _ (x i) (x' i) ≍ f i _ (y i) (y' i) := by
  suffices ∀ i {r s} {x x' : S i r} {y y' : S i s}, r = s → x ≍ y → x' ≍ y' →
      f i r x x' ≍ f i s y y' from
    (hab.and (h.and h')).mono fun i hi => this i hi.1 hi.2.1 hi.2.2
  rintro i r _ x x' y y' rfl
  simp only [heq_iff_eq]
  rintro rfl rfl
  rfl

private theorem bounded_of {x : ∀ i, S i (a i)} {y : ∀ i, S i (b i)}
    (hab : ∀ᶠ i in u, a i = b i) (h : ∀ᶠ i in u, x i ≍ y i)
    (hx : BT.Bounded u x) : BT.Bounded u y := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  filter_upwards [hc, ae_scalar hab h (fun _ _ z => dist z 0)] with i hx hy
  exact hy.ge.trans hx

private def changeRow (hab : ∀ᶠ i in u, a i = b i) {Z : BT.Space}
    (L : BT.Limit u (fun i => S i (a i)) Z) : BT.Limit u (fun i => S i (b i)) Z where
  Rep y p := ∃ x, L.Rep x p ∧ ∀ᶠ i in u, x i ≍ y i
  rep_iff y := by
    constructor
    · rintro ⟨_, x, hx, h⟩
      exact bounded_of hab h hx.bounded
    · intro hy
      have hba := hab.mono fun i hi => hi.symm
      obtain ⟨x, h⟩ := exists_change hba y
      obtain ⟨p, hp⟩ := (L.rep_iff _).mpr (bounded_of hba h hy)
      exact ⟨p, x, hp, h.mono fun i hi => hi.symm⟩
  surj p := by
    obtain ⟨x, hx⟩ := L.surj p
    obtain ⟨y, h⟩ := exists_change hab x
    exact ⟨y, x, hx, h⟩
  rep_zero := by
    refine ⟨_, L.rep_zero, ?_⟩
    filter_upwards [hab] with i hi
    rw [hi]
  rep_sup := by
    rintro _ _ _ _ ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    exact ⟨_, L.rep_sup hx hx', ae_op hab h h' (fun _ _ => (· ⊔ ·))⟩
  rep_inf := by
    rintro _ _ _ _ ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    exact ⟨_, L.rep_inf hx hx', ae_op hab h h' (fun _ _ => (· ⊓ ·))⟩
  rep_shift := by
    rintro _ _ ⟨x, hx, h⟩ t
    exact ⟨_, L.rep_shift hx _, ae_op hab h h (fun _ _ z _ => shift z t)⟩
  tendsto_mass := by simpa using L.tendsto_mass
  tendsto_rk := by
    rintro _ _ ⟨x, hx, h⟩
    exact (L.tendsto_rk hx).congr' (ae_scalar hab h fun _ _ => rk)

theorem nonempty (R : Row.Limit u C D) (S : ∀ i, LMS (C i) t) :
    Nonempty (Spaces R S) := by
  choose a ha using R.surj
  have h (A) : ∃ Z : BT.Space.{v}, Nonempty (BT.Limit u (fun i => S i (a A i)) Z) :=
    BT.exists_limit (m := 1) (r := 0) (by simp) (by simp)
  choose Z hZ using h
  refine ⟨⟨Z, fun {b A} hb => changeRow ((R.rep_iff (ha A)).mp hb) (hZ A).some, ?_⟩⟩
  rintro b c A hb hc x p y ⟨z, hz, h₁⟩ h₂
  exact ⟨z, hz, (h₁.and h₂).mono fun i hi => hi.1.trans hi.2⟩

/-! Descending a binary operation. -/

variable (K : Spaces R S)

/-- Descend a pointwise partial operation (encoded as a ternary relation).
We only need control on some fixed row representatives: there the operation is
contained in a total operation with the indicated bounds. -/
theorem descend (ha : R.Rep a A) (hb : R.Rep b B) (hc : R.Rep c E)
    (p : K.space A) (q : K.space B)
    (P : ∀ i {a b c}, S i a → S i b → S i c → Prop)
    (f : ∀ i, S i (a i) → S i (b i) → S i (c i))
    (hs : ∀ᶠ i in u, ∀ x y z, P i x y z → f i x y = z)
    (hd : ∀ i x y, dist (f i x y) 0 ≤ dist x 0 + dist y 0)
    (hr : ∀ i x x' y y', rdist (f i x y) (f i x' y') ≤ rdist x x' + rdist y y') :
    ∃ t, ∀ {a' b' c'} {ha' : R.Rep a' A} {hb' : R.Rep b' B} (hc' : R.Rep c' E)
      {x y} {z : ∀ i, S i (c' i)}, (K.row ha').Rep x p → (K.row hb').Rep y q →
      (∀ᶠ i in u, P i (x i) (y i) (z i)) → (K.row hc').Rep z t := by
  obtain ⟨xo, hxo⟩ := (K.row ha).surj p
  obtain ⟨yo, hyo⟩ := (K.row hb).surj q
  have bound {x y} (hx : (K.row ha).Rep x p) (hy : (K.row hb).Rep y q) :
      BT.Bounded u (fun i => f i (x i) (y i)) := by
    obtain ⟨m, hm⟩ := hx.bounded
    obtain ⟨n, hn⟩ := hy.bounded
    exact ⟨m + n, (hm.and hn).mono fun i hi => (hd i _ _).trans (add_le_add hi.1 hi.2)⟩
  obtain ⟨t, ht⟩ := ((K.row hc).rep_iff _).mpr (bound hxo hyo)
  use t
  intro a' b' c' ha' hb' hc' x' y' z' hx' hy' hP
  have ea := (R.rep_iff ha').mp ha
  have eb := (R.rep_iff hb').mp hb
  have ec := (R.rep_iff hc').mp hc
  obtain ⟨x, ex⟩ := exists_change ea x'
  obtain ⟨y, ey⟩ := exists_change eb y'
  obtain ⟨z, ez⟩ := exists_change ec z'
  have hx := K.transfer ha hx' ex
  have hy := K.transfer hb hy' ey
  have hf : (K.row hc).Rep (fun i => f i (x i) (y i)) t := by
    refine ht.of_rdist (bound hx hy) (squeeze_zero (fun i => rdist_nonneg ..)
      (fun i => hr i ..) ?_)
    simpa using (hxo.tendsto_rdist hx).add (hyo.tendsto_rdist hy)
  apply K.transfer hc' hf
  have lift : ∀ i {a' b' c'} {x' : S i a'} {y' : S i b'} {z' : S i c'},
      a' = a i → b' = b i → c' = c i → x' ≍ x i → y' ≍ y i → z' ≍ z i →
      P i x' y' z' → P i (x i) (y i) (z i) := by
    rintro i _ _ _ _ _ _ rfl rfl rfl
    simp only [heq_iff_eq]
    rintro rfl rfl rfl h
    exact h
  filter_upwards [hs, ea, eb, ec, ex, ey, ez, hP] with i h ea eb ec ex ey ez hP
  exact (heq_of_eq (h _ _ _ (lift i ea eb ec ex ey ez hP))).trans ez.symm

end Spaces
end OAI.NumberTheory.Langlands.LMS.VLimit

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatSat.Test
import OAI.NumberTheory.Langlands.FundamentalCurve.MatSat.Reserve
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Matrix saturation inside a rational ring of operators

A variant of `Saturation` adapted to generating operator
signals (no stage here; we also ensure inversion closure).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatSat

variable {k L : Type} [Field k] [Ring L] [Algebra k L]

abbrev Call (L : Type) := Σ n, Slot n → L

structure Battery (R : Subalgebra k L) where
  unit (i : Call L) : Mat i.1 k →+* L
  mem (i a) : unit i a ∈ R
  commute {i j} : i ≠ j → ∀ a b, Commute (unit i a) (unit j b)

namespace Battery

variable {R : Subalgebra k L} (b : Battery R)

def Fresh (s : Set L) := ∀ i a, ∀ x ∈ s, Commute (b.unit i a) x

private def Solved (i : Call L) (s : Set L) : Prop :=
  ∃ y, solves i.2 y ∧ Set.range y ⊆ s

private lemma Solved.mono {i : Call L} {s t} (h : Solved i s) (st : s ⊆ t) : Solved i t :=
  h.imp fun _ ⟨a,b⟩ => ⟨a,b.trans st⟩

private structure Ready (s : Set L) : Prop where
  sub : s ⊆ R
  comm : ∀ x ∈ s, ∀ y ∈ s, Commute x y
  active (i : Call L) : Solved i s ∨ ∀ a, ∀ x ∈ s, Commute (b.unit i a) x

variable {b} {s : Set L}

private lemma extend (hs : b.Ready s) : ∃ t, s ⊆ t ∧ Maximal b.Ready t := by
  refine zorn_le_nonempty₀ {s | b.Ready s} ?_ s hs
  intro c hc ch _ _
  refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun _ ht => Set.subset_sUnion_of_mem ht⟩
  · exact Set.sUnion_subset fun _ h => (hc h).sub
  · rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩
    rcases ch.total hs ht with st|ts
    · exact (hc ht).comm x (st hx) y hy
    · exact (hc hs).comm x hx y (ts hy)
  · intro i
    apply or_iff_not_imp_left.mpr
    rintro hn a x ⟨t,ht,hx⟩
    rcases (hc ht).active i with h|h
    · exact (hn (h.mono (Set.subset_sUnion_of_mem ht))).elim
    · exact h a x hx

/-- Double centralizer elements belong at a maximal ready state. -/
private lemma absorb (h : Maximal b.Ready s) {x} (hx : x ∈ R)
    (hc : ∀ z, (∀ y ∈ s, Commute z y) → Commute z x) :
    x ∈ s := by
  have hc' (z) (hz : z ∈ s) := hc z (h.1.comm z hz)
  have le := Set.subset_insert x s
  have r : b.Ready (insert x s) := by
    refine ⟨Set.insert_subset hx h.1.sub, ?_, ?_⟩
    · rintro y (rfl|hy) z (rfl|hz)
      · exact Commute.refl _
      · exact (hc' z hz).symm
      · exact hc' y hy
      · exact h.1.comm y hy z hz
    · intro i
      rcases h.1.active i with a|u
      · exact .inl (a.mono le)
      right
      rintro a z (rfl|hz)
      · exact hc _ (u a)
      · exact u a z hz
  exact h.2 r le (Set.mem_insert ..)

@[implicit_reducible] private def alg (h : Maximal b.Ready s) : Subalgebra k L where
  carrier := s
  mul_mem' hx hy := absorb h (R.mul_mem (h.1.sub hx) (h.1.sub hy))
    (fun _ hz => (hz _ hx).mul_right (hz _ hy))
  add_mem' hx hy := absorb h (R.add_mem (h.1.sub hx) (h.1.sub hy))
    (fun _ hz => (hz _ hx).add_right (hz _ hy))
  algebraMap_mem' c := absorb h (R.algebraMap_mem c) (fun z _ => (Algebra.commutes c z).symm)

private lemma solved (h : Maximal b.Ready s) {A : Type} [CommRing A] (f : A →+* L)
    (hf : ∀ x, f x ∈ s) {n} {t : Slot n → A} (ht : Valid t) : Solved ⟨n, f ∘ t⟩ s := by
  let i : Call L := ⟨n, f ∘ t⟩
  rcases h.1.active i with a|u
  · exact a
  let y := scan f (b.unit i) ∘ mats t
  have hs : solves (f ∘ t) y := scan_solves _ _ (fun a x => u a _ (hf x)) ht
  have c (x) (hx : x ∈ s) (j) : Commute x (y j) :=
    scan_commute _ _ (fun _ _ => h.1.comm x hx _ (hf _)) (fun a => (u a x hx).symm)
  let s' := s ∪ Set.range y
  have so : Solved i s' := ⟨y, hs, Set.subset_union_right⟩
  have le : s ⊆ s' := Set.subset_union_left
  have r : b.Ready s' := by
    refine ⟨Set.union_subset h.1.sub ?_, ?_, ?_⟩
    · rintro _ ⟨j,rfl⟩
      exact scan_mem (S := R.toSubring) _ _ (fun _ _ => h.1.sub (hf _)) (b.mem i)
    · rintro x (hx|⟨j,rfl⟩) z (hz|⟨l,rfl⟩)
      · exact h.1.comm x hx z hz
      · exact c x hx l
      · exact (c z hz j).symm
      · exact hs.commute j l
    · intro j
      by_cases e : j = i
      · exact .inl (e.symm ▸ so)
      rcases h.1.active j with a|fr
      · exact .inl (a.mono le)
      right
      rintro a x (hx|⟨l,rfl⟩)
      · exact fr a x hx
      · exact scan_commute _ _ (fun _ _ => fr a _ (hf _)) (b.commute e a)
  exact so.mono (h.2 r le)

/-- A fresh battery over a commutative representation permits extension
to a matrix-closed commutative ring. -/
theorem ripe {A : CommAlgCat.{0} k} (f : A →ₐ[k] L) (hf : ∀ a, f a ∈ R)
    (fr : b.Fresh (Set.range f)) (ri : ∀ x : Lˣ, (x : L) ∈ R → ↑x⁻¹ ∈ R) :
    ∃ (S : CommAlgCat.{0} k) (g : S →ₐ[k] L) (u : A →ₐ[k] S), g.comp u = f ∧
      (∀ a, g a ∈ R) ∧ (∀ a, IsUnit (g a) → IsUnit a) ∧ Closed S := by
  obtain ⟨s,hs,h⟩ := extend (b := b) (s := Set.range f) ⟨
    Set.range_subset_iff.mpr hf,
    by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact (Commute.all x y).map _,
    fun i => .inr (fr i)⟩
  let B := alg h
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun x y => Subtype.ext (h.1.comm _ x.2 _ y.2) }
  refine ⟨.of k B, B.val, f.codRestrict B (fun a => hs ⟨a,rfl⟩), rfl,
    fun x => h.1.sub x.2, ?_, ?_⟩
  · intro x hx
    have hx' : (hx.unit : L) ∈ s := x.2
    have hi : (↑hx.unit⁻¹ : L) ∈ s := absorb h (ri _ (h.1.sub hx'))
      (fun _ hz => (hz _ hx').units_inv_right)
    exact ⟨⟨x, (⟨_,hi⟩ : B), Subtype.ext (Units.mul_inv hx.unit), Subtype.ext (Units.inv_mul hx.unit)⟩, rfl⟩
  · intro n t ht
    obtain ⟨y,sy,sub⟩ := solved h B.val.toRingHom (fun x => x.2) ht
    exact ⟨fun i => ⟨y i, sub ⟨i,rfl⟩⟩,
      solves.of_injective (f := B.val.toRingHom) sy Subtype.val_injective⟩

end Battery

end OAI.NumberTheory.Langlands.FundamentalCurve.MatSat

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Shadow Cardinal MatSat

variable {k W : Type} [Field k] {G : Ground} {A : Arena G}
  {P : Pool W} {d : Model k P} (s : Scores A d.R)

/-- Matrices of all sizes and the cardinal bound. -/
structure Charged : Prop where
  small : #d.R ≤ P.κ
  units (n) : ∃ f : Mat n k →+* d.R, ∀ a, s.rat (f a)

variable [s.Play d]

def ratAlg : Subalgebra k d.R where
  carrier := {x | s.rat x}
  algebraMap_mem' c := (s.clear_algebraMap c).rat
  add_mem' := s.rat_add
  mul_mem' := s.mul.rat

variable {s}

lemma Charged.battery (h : s.Charged) (I : Finset P.I) :
    ∃ b : Battery s.ratAlg, b.Fresh (d.onWord I) := by
  have bound : #(Call d.R) ≤ P.κ := by
    rw [mk_sigma]
    have ht (n : ℕ) : #(Slot n → d.R) ≤ P.κ := by
      rw [mk_arrow, mk_fintype (Slot _), lift_natCast, power_natCast, lift_uzero]
      exact (pow_le_pow_left' h.small _).trans (power_nat_le P.aleph0_le)
    apply (sum_le_sum _ _ ht).trans
    rw [sum_const, lift_uzero, mk_nat, lift_uzero]
    exact mul_le_of_le P.aleph0_le P.aleph0_le le_rfl
  obtain ⟨c,cinj,pair⟩ := Place.columns_avoiding P.wire P.aleph0_le P.size
    (fun _ => (P.fiber _).ge) (lift_le.mpr bound) I
    ((mk_lt_aleph0_iff.mpr inferInstance).trans_le P.aleph0_le)
  choose f hf using h.units
  let b : Battery s.ratAlg := {
    unit i := (d.move (c i)).toRingHom.comp (f i.1)
    mem i a := (s.pres_move (c i)).rat (hf i.1 a)
    commute {i j} hij a a' := by
      obtain ⟨_,ha⟩ := d.cover (f i.1 a)
      obtain ⟨_,ha'⟩ := d.cover (f j.1 a')
      apply d.commute (d.move_mem (c i) ha) (d.move_mem (c j) ha')
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨_,_,rfl⟩ ⟨_,_,h⟩
      exact pair hij _ _ h.symm
  }
  refine ⟨b, fun i a x hx => ?_⟩
  obtain ⟨_,ha⟩ := d.cover (f i.1 a)
  apply d.commute (d.move_mem (c i) ha) hx
  rw [Finset.disjoint_left]
  simp only [Finset.mem_map]
  rintro _ ⟨_,_,rfl⟩
  exact cinj i _

lemma Charged.ripe (h : s.Charged) {R : CommAlgCat.{0} k}
    (f : R →ₐ[k] d.R) (hr : ∀ a, s.rat (f a)) {I} (hi : ∀ a, f a ∈ d.onWord I) :
    ∃ (S : CommAlgCat.{0} k) (g : S →ₐ[k] d.R) (u : R →ₐ[k] S), g.comp u = f ∧
      (∀ a, s.rat (g a)) ∧ (∀ a, IsUnit (g a) → IsUnit a) ∧ Closed S := by
  obtain ⟨b,fr⟩ := h.battery I
  apply b.ripe f hr _ (fun x hx => (s.unit x).rat hx)
  rintro i a _ ⟨x,rfl⟩
  exact fr _ _ _ (hi x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Scores

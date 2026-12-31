module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.ColumnLift
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.ColumnRail

/-!
# Normal comparison of through-columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt Rates Digit

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z : Fr p ι} {q : ℚ} {d : ℝ}

local notation "K" => Tilt p (Cp p)
local notation "R" => FrameC p
local notation "A" => AinfC p

variable {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]
  {X Y Z : Submodule (AinfC p) V}

/-- Column inclusion up to p power. -/
def FitsIn (k : ℤ) (X Y : Submodule A V) : Prop :=
  ∀ x ∈ X, (p:ℚ)^k • x ∈ Y

namespace FitsIn

variable {k l : ℤ}

lemma of_le (h : X ≤ Y) : FitsIn 0 X Y := fun _ hx => by simpa using h hx

lemma refl : FitsIn 0 X X := of_le le_rfl

lemma trans (h : FitsIn k X Y) (g : FitsIn l Y Z) : FitsIn (k+l) X Z := by
  intro x hx
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [add_comm, zpow_add₀ hp, mul_smul]
  exact g _ (h _ hx)

lemma mono (h : FitsIn k X Y) (g : k ≤ l) : FitsIn l X Y := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le g
  apply h.trans
  intro x hx
  rw [zpow_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact Y.toAddSubmonoid.nsmul_mem hx _

lemma le (h : FitsIn k X Y) (hk : k ≤ 0) : X ≤ Y := by
  intro x hx
  simpa using h.mono hk x hx

end FitsIn

lemma fitsIn_gallery {r} (a : Gallery X Y r) : FitsIn 1 X Y := by
  intro x hx
  rw [zpow_one, Nat.cast_smul_eq_nsmul]
  exact a.prime_mul _ hx

namespace Link

variable {C H C' H' : Fr p ι} {a : ℚ} {r : ℕ} {d' v : ℝ}

/-- Exact comparison in which helper shadow lies in target. -/
lemma positioned (l : Link d d' a C H C' H' r v)
    (h : SubAt d H z) (hd : 0 < d) (hd' : d' ≤ d) :
    ∃ x y x' y', Square a x y x' y' r v ∧
      Like d C x ∧ Like d H y ∧ Like d' C' x' ∧ Like d' H' y' ∧
      columnsOf y ≤ columnsOf z := by
  obtain ⟨x, y, x', y', hs, h1, h2, h3, h4⟩ := l
  obtain ⟨g, hg, hl⟩ := lift_columns (h2.2.trans h) hd
  exact ⟨_, _, _, _, hs.left g, h1.trans (hl x).symm, h2.trans (hl y).symm,
    h3.trans (((hl x').mono hd').symm), h4.trans (((hl y').mono hd').symm), hg⟩

/-- Output fits through z costing one p. -/
lemma upper (l : Link d d' a C H C' H' r v)
    (h1 : SubAt d C z) (h2 : SubAt d H z) (hd : 0 < d) (hd' : d' ≤ d) :
    SubAt d' C' z ∧
    ∃ z', SubAt d' H' z' ∧ FitsIn 1 (columnsOf z') (columnsOf z) := by
  obtain ⟨_, _, _, _, hs, e1, _, e3, e4, h⟩ := l.positioned h2 hd hd'
  obtain ⟨a, b, _⟩ := Portico.coords hs
  exact ⟨e3.1.trans ((subAt a.le _).trans ((e1.2.trans h1).mono hd')),
    _, e4.1, fun _ hx => h (fitsIn_gallery b _ hx)⟩

lemma congr (l : Link d d' a C H C' H' r v)
    {D I D' I' : Fr p ι} (hc : Like d D C) (hi : Like d I H)
    (hc' : Like d' D' C') (hi' : Like d' I' H') :
    Link d d' a D I D' I' r v := by
  obtain ⟨_, _, _, _, hs, e1, e2, e3, e4⟩ := l
  exact ⟨_, _, _, _, hs, hc.trans e1, hi.trans e2, hc'.trans e3, hi'.trans e4⟩

variable [DegreeAPI p] [SpanAPI p]

lemma degree (l : Link d d' a C H C' H' r v) (hd : 0 < d) (hd' : 0 < d') :
    (deg C' : ℝ) = deg C + (r:ℝ) ∧ (deg H : ℝ) = deg H' + (r:ℝ) := by
  obtain ⟨_, _, _, _, hs, e1, e2, e3, e4⟩ := l
  obtain ⟨a, b, _⟩ := Portico.coords hs
  rw [e1.degree hd, e2.degree hd, e3.degree hd', e4.degree hd']
  exact ⟨gallery_degree a, gallery_degree b⟩

open Real

lemma normal (l : Link d d' a C H C' H' r v)
    {t n u : ℝ} (fit : n + exp u * v ≤ t) (hn : 0 < n) (ht : 0 ≤ t)
    (hd : d = (t+n)*exp (-u)) (hd' : d' = n * exp (-u))
    (hy : SubAt d H z)
    {U W : Fr p ι}
    (hc : columnsOf C ≤ columnsOf U) (hh : columnsOf H ≤ columnsOf W)
    (hc' : columnsOf C' ≤ columnsOf U) (hh' : columnsOf H' ≤ columnsOf W)
    (hm : (columnsOf U).map (a • LinearMap.id) ≤ columnsOf W)
    {k b : ℤ} (ha : a = (p:ℚ)^k) (hw : 1 + k ≤ b) (hb : 1 ≤ b)
    (hU : FitsIn (-b) (columnsOf z) (columnsOf U))
    (hW : FitsIn (-b) (columnsOf z) (columnsOf W)) :
    Normal (exp u) t n (columnsOf U) (columnsOf W) (columnsOf C) (columnsOf H)
      (columnsOf C') (columnsOf H') a ((deg H : ℝ) - deg W - r) v := by
  have hp : 0 < d' := by rw [hd']; exact mul_pos hn (exp_pos _)
  have le : d' ≤ d := by rw [hd', hd]; gcongr; linarith
  have hdp := hp.trans_le le
  have hw₁ : t+n ≤ exp u * d := by rw [hd, mul_comm (t+n), ← mul_assoc, ← exp_add]; simp
  have hw₂ : n ≤ exp u * d' := by rw [hd', mul_comm n, ← mul_assoc, ← exp_add]; simp
  obtain ⟨x, y, x', y', hs, e1, e2, e3, e4, h⟩ := l.positioned hy hdp le
  obtain ⟨gx, gy, _⟩ := Portico.coords hs
  have h1 : FitsIn k (columnsOf x) (columnsOf y') := by
    intro w hw
    rw [← ha]
    exact Portico.enter hs ⟨_, hw⟩
  have h2 : FitsIn 1 (columnsOf y') (columnsOf z) :=
    fun _ hw => h (fitsIn_gallery gy _ hw)
  have h3 := ((h1.trans h2).trans hU).le (by omega)
  have h4 := (h2.trans hW).le (by omega)
  have h5 := gx.le.trans h3
  have h6 := gy.le.trans h4
  refine ⟨fit, _, _, _, _,
    e1.match_columns hc h3 (exp_pos _) hdp.le hw₁,
    e2.match_columns hh h6 (exp_pos _) hdp.le hw₁,
    ?_,
    e3.symm.match_columns h5 hc' (exp_pos _) hp.le hw₂,
    e4.symm.match_columns h4 hh' (exp_pos _) hp.le hw₂⟩
  rw [e2.degree hdp]
  exact Portico.comparator hs hm h3 h4 (opaque_columns h4) (rail_columns h6)

end Link
end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

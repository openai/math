module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack.PackPrice
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Rank

/-! # Refreshing by a prefix -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

section
variable {C : TriCat.{0}} (P : Price C) {X Y Z : C} {J : Type} [Fintype J]

private lemma r_cone (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    P.r p Z = (P.r p Y - P.rk p f) + (P.r (p-1) X - P.rk (p-1) f) := by
  simp only [P.r_eq, P.rk_cone _ t, sub_add_cancel]
  ring

open Limits Preadditive

private lemma lowConeSum {p : ℝ} (x : Pack X J) (y : Pack Y J)
    (h : ∀ j, ∃ Z, C.ext (x.obj j) (y.obj j) Z ∧ P.Low p Z) :
    ∃ Z, C.ext X Y Z ∧ P.Low p Z := by
  choose B t low using h
  choose f g v using t
  let u := ∑ j, x.proj j ≫ f j ≫ y.incl j
  have e (j) : x.incl j ≫ u = f j ≫ y.incl j := by
    rw [comp_sum, Finset.sum_eq_single j]
    · rw [←Category.assoc, x.same, Category.id_comp]
    · intro k _ n; rw [←Category.assoc, x.diff n.symm, zero_comp]
    · simp
  obtain ⟨_,_,z⟩ := C.cone u
  refine ⟨_, z.ext, P.low_iff_r.mpr fun a l => ?_⟩
  rw [r_cone P _ z, x.rk P _ y f u e, x.rk P _ y f u e, x.r, y.r,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← r_cone P a (v j)]
  exact P.low_iff_r.mp (low j) _ l

end

open ArithmeticShtukas.Detect.Signal

lemma Pack.bow {Y : RatSlot} {J : Type} [Fintype J] {X : Y.Act} (x : Pack X J)
    (A : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow Y.Act) (p : ℝ) :
    bowMiss Y A p X = ∑ j, bowMiss Y A p (x.obj j) := by
  have h := (x.map A.exactA).rk (Y.P I) p (x.map A.exactT)
    (fun j => A.β.app (x.obj j)) (A.β.app X) (fun j => A.β.naturality (x.incl j))
  unfold bowMiss
  rw [h, (x.map A.exactT).r, Finset.sum_sub_distrib]
  rfl

variable {R : Route} {s : Show R} {a b C ε δ : ℝ} {i t k : ℕ}

private lemma refreshHot {X : (R.X i).Act} {x : Parcel R i X}
    (cap : a ≤ 2) (c : 16 ≤ C) (h : Hot s t a b ε x) (sm : Small ε)
    (A : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow (R.X i).Act) (j : ℕ) (Y : x.J → (R.X i).Act)
    (g : ∀ r, Good (R.Q i) A (s.φ t) (2*ε) R.base C j
      (s.read t i (x.addr r)) (x.p.obj r) (Y r)) :
    ∃ Z, ∃ y : Parcel R i Z,
      Hot s t (2*a) (b/C) (8192*ε) y ∧
      (∃ W, (R.X i).Act.ext Z ((A^j).T.obj X) W ∧ (R.Q i).Low (R.base+1) W) ∧
      bowMiss _ A R.base Z = ∑ r, bowMiss _ A R.base (Y r) := by
  rcases sm with ⟨ep,es⟩
  obtain ⟨B⟩ := BiproData.exists_data (fun r => (R.X i).Act.pack (Y r))
  let Z := (R.X i).Act.unpack B.obj
  let y : Parcel R i Z := ⟨_, Pack.ofData B, x.addr, .full _⟩
  refine ⟨Z,y,?_,?_, y.p.bow A R.base⟩
  · have m : (R.Q i).mass Z ≤ 2 * (R.Q i).mass X := by
      rw [y.p.mass, x.p.mass, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => (g r).upper
    have l : score s t x ≤ C * (R.Q i).mass Z := by
      rw [score, y.p.mass, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => (g r).lower
    have d : (R.Q i).mass Z - score s t y ≤
        ((R.Q i).mass X - score s t x) + 1000*(2*ε)*(R.Q i).mass X := by
      rw [score, score, y.p.mass, x.p.mass, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => (g r).deficit
    have d' : (R.Q i).mass Z - score s t y ≤ 6001*ε := by
      have := mul_le_mul_of_nonneg_left (show (R.Q i).mass X ≤ 3 by linarith [h.mass]) ep.le
      linarith [h.deficit]
    have v : b/C ≤ (R.Q i).mass Z + ε := by
      rw [div_le_iff₀ (by linarith)]
      linarith [h.value, mul_le_mul_of_nonneg_left c ep.le]
    refine ⟨h.live, ?_, by linarith [h.mass], by linarith, by linarith⟩
    exact (y.p.icc ..).mpr fun r => ⟨fun _ l => (g r).band.1 (by linarith),
      (R.Q i).low_mono (g r).band.2 (by linarith)⟩
  · apply lowConeSum (R.Q i) y.p (x.p.map (A^j).exactT)
    intro r
    obtain ⟨_,_,_,_,_,_,_,_,t,_,l⟩ := (g r).image
    exact ⟨_, t.ext, l⟩

lemma Prepares.refresh {A : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow (R.X (i+1)).Act} {S : (R.X (i+1)).Act ⥤ (R.X i).Act}
    (p : Prepares s i k A S C δ)
    (re : Reseed) (sig : Signals s)
    (cap : a ≤ 2) (c : 16 ≤ C) (sm : Small ε)
    (d : 0 ≤ δ) (pos : 0 < k) (budget : k * δ ≤ ε) (b : ℝ) :
    ∀ᶠ t in atTop, ∀ X, ∀ x : Parcel R (i+1) X, Hot s t a b ε x →
      ∃ j : Fin k, ∃ Z, ∃ y : Parcel R (i+1) Z,
        Hot s t (2*a) (b/C) (8192*ε) y ∧
        (∃ W, (R.X (i+1)).Act.ext Z ((A^j.val).T.obj X) W ∧
          (R.Q (i+1)).Low (R.base+1) W) ∧ bowMiss _ A R.base Z ≤ 6/k := by
  filter_upwards [p.quick] with t qt
  intro X x h
  have ep := sm.1
  have es := sm.2
  have re' := re (P := R.Q (i+1)) (E := 2*ε) d pos (by linarith) (by linarith) (by linarith)
    c (sig.low t) (sig.high t) p.source
    ⟨p.gloveT.phase 0 (Nat.zero_le _), p.gloveT.mass 0 (Nat.zero_le _)⟩ p.charge
    (X := x.p.obj) (fun r => qt _ (h.live r))
  rw [show 2*ε/2 = ε by ring] at re'
  obtain ⟨j,l,Y,g,m⟩ := re' ((x.p.icc ..).mp h.phase)
  obtain ⟨Z,y,v,w,e⟩ := refreshHot cap c h sm A j Y g
  refine ⟨⟨j,l⟩,Z,y,v,w,?_⟩
  rw [e]
  refine m.trans ?_
  rw [← x.p.mass]
  exact (mul_le_mul_of_nonneg_left
    (show (R.Q (i+1)).mass X ≤ 3 by linarith [h.mass]) (by positivity)).trans_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay

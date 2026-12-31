module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JetAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Neumann

/-!
# Lifting truncated matrix entries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.OAI.NumberTheory.Langlands.Witt

section

variable {G : Ground} {F : FieldOver G} {Q : Osc F} {m : ℕ∞} {δ r : ℝ}

namespace Osc

open Langlands


lemma digit_le_iff {x : WittVector G.p Q.B} (i : ℕ) :
    ‖x.digit i‖ ≤ Real.exp (-δ) ↔ ‖x.coeff i‖ ≤ Real.exp (-δ * G.p^i) := by
  rw [← WittVector.digit_pow, norm_pow_eq, mul_comm, ← Nat.cast_pow, Real.exp_nat_mul,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
      (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out))]

lemma jetDeep_iff {j : Q.MerJet m} :
    Q.JetDeep j δ ↔ ∃ x : Q.WB, ‖x‖ ≤ Real.exp (-δ) ∧ Q.toMerJet m x = j := by
  constructor
  · intro h
    have hd (i : ℕ) : ‖j.out.digit i‖ ≤ Real.exp (-δ) := by
      rw [digit_le_iff,JetRing.out_coeff]
      split
      · exact h ..
      · simpa using (Real.exp_pos _).le
    obtain ⟨x,hx⟩ := (Witt.WB.exists_witt _).mpr ⟨_,hd⟩
    refine ⟨x,Witt.WB.norm_le.mpr fun i => ?_,?_⟩
    · rw [Witt.WB.digit,hx]; exact hd i
    · rw [toMerJet,RingHom.comp_apply,hx,JetRing.of_out]
  · rintro ⟨x,hx,rfl⟩ i hi
    rw [toMerJet,RingHom.comp_apply,JetRing.coeff_of,← digit_le_iff]
    exact Witt.WB.norm_le.mp hx i


/-- `P` allows the optional extra requirement on specialization via `f`. -/
lemma lift_scalar {x : Q.WB} {j : Q.MerJet m} (hj : Q.JetDeep (j - Q.toMerJet m x) δ)
    {P : Prop} (f : P → Q.Hom F.osc) (v : P → F.osc.WB)
    (hv : ∀ p, ‖(f p).wb x - v p‖ ≤ Real.exp (-δ))
    (he : ∀ p, (f p).merJet m j = F.osc.toMerJet m (v p)) :
    ∃ y, ‖x - y‖ ≤ Real.exp (-δ) ∧ Q.toMerJet m y = j ∧ ∀ p, (f p).wb y = v p := by
  obtain ⟨y,hy,yj⟩ : ∃ y, ‖x-y‖ ≤ Real.exp (-δ) ∧ Q.toMerJet m y = j := by
    obtain ⟨e,hk,hj⟩ := jetDeep_iff.mp hj
    exact ⟨x + e,by simpa,by rw [map_add,hj,add_sub_cancel]⟩
  by_cases p : P
  · let c := v p - (f p).wb y
    have hc : ‖c‖ ≤ Real.exp (-δ) := by
      dsimp only [c]
      rw [← sub_add_sub_cancel _ ((f p).wb x), ← map_sub]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
        (by rw [norm_sub_rev]; exact hv p) (((f p).wb_bound _).trans hy))
    refine ⟨y + Q.incl.wb c, ?_, ?_, fun _ => ?_⟩
    · rw [← sub_sub,sub_eq_add_neg (x-y)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le hy (by rw [norm_neg]; exact (Q.incl.wb_bound c).trans hc))
    · dsimp only [c]
      rw [map_add,yj, ← Hom.merJet_toMerJet, map_sub, ← Hom.merJet_toMerJet,
        yj, he, sub_self, map_zero, add_zero]
    · rw [map_add, ← RingHom.comp_apply, ← Hom.wb_comp, Hom.comp_incl,
        show F.osc.incl = .id F.osc from rfl, Hom.wb_id, RingHom.id_apply]
      exact add_sub_cancel ..
  · exact ⟨y,hy,yj,fun u => (p u).elim⟩

end Osc

open Gauge

lemma lift_gauge {n : ℕ} {E : Type} (hr : 0 ≤ r) (hδ : r < δ)
    {x : Gauge n E Q.WB} (hx : x.Pole r)
    {j : Gauge n E (Q.MerJet m)}
    (hj : ∀ e k l, Q.JetDeep (matrix j e k l - Q.toMerJet m (matrix x e k l)) δ)
    {P : Prop} (f : P → Q.Hom F.osc) (v : P → Gauge n E F.osc.WB)
    (hv : ∀ p, (Gauge.map (f p).wb x).Agrees (v p) δ)
    (he : ∀ p, Gauge.map ((f p).merJet m) j = Gauge.map (F.osc.toMerJet m) (v p)) :
    ∃ y, x.Agrees y (δ - 2*r) ∧ Gauge.map (Q.toMerJet m) y = j ∧
      ∀ p, Gauge.map (f p).wb y = v p := by
  choose z hz zj zv using fun e k l =>
    Osc.lift_scalar (hj e k l) f (fun p => matrix (v p) e k l)
      (fun p => (hv p).1 e k l)
      (fun p => congrArg (fun g => matrix g e k l) (he p))
  obtain ⟨y,hy,yz⟩ := hx.perturb hr hδ (z := fun e => Matrix.of (z e)) hz
  refine ⟨y,hy,matrix_injective ?_,fun p => matrix_injective ?_⟩
  · rw [matrix_map,yz]; ext e k l : 2; exact zj e k l
  · rw [matrix_map,yz]; ext e k l : 2; exact zv e k l p

end

namespace Shape.Matrices

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {Q : Osc F} {m : ℕ∞}
  {r δ : ℝ} {x : S.Matrices Q.WB} {j : S.Matrices (Q.MerJet m)}

lemma JetAgrees.lift_aux (hr : 0 ≤ r) (hδ : r < δ)
    (hx : x.Pole r) (hj : JetAgrees Q j (x.merJet m) δ)
    {P : Prop} (f : P → Q.Hom F.osc) (v : P → S.Matrices F.osc.WB)
    (hv : ∀ p, (map (f p).wb x).Agrees (v p) δ)
    (he : ∀ p, map ((f p).merJet m) j = (v p).merJet m) :
    ∃ y, x.Agrees y (δ - 2*r) ∧ y.merJet m = j ∧ ∀ p, map (f p).wb y = v p := by
  choose a ha aj av using fun i k =>
    lift_gauge hr hδ (hx.before i k) (hj.before i k) f (fun p => (v p i).before k)
      (fun p => (hv p).before i k)
      (fun p => congrArg (fun n => (n i).before k) (he p))
  choose b hb bj bv using fun i =>
    lift_gauge hr hδ (hx.last i) (hj.last i) f (fun p => (v p i).last)
      (fun p => (hv p).last i)
      (fun p => congrArg (fun n => (n i).last) (he p))
  exact ⟨fun i => (a i,b i),⟨ha,hb⟩,
    funext fun i => Profile.VertexData.ext (aj i) (bj i),
    fun p => funext fun i => Profile.VertexData.ext (fun k => av i k p) (bv i p)⟩

lemma JetAgrees.lift (hr : 0 ≤ r) (hδ : r < δ)
    (hx : x.Pole r) (hj : JetAgrees Q j (x.merJet m) δ) :
    ∃ y, x.Agrees y (δ - 2*r) ∧ y.merJet m = j := by
  obtain ⟨y,hy,yj,_⟩ := hj.lift_aux hr hδ hx False.elim False.elim (fun _ => by contradiction)
    (fun _ => by contradiction)
  exact ⟨y,hy,yj⟩

end Shape.Matrices

theorem jetLiftAPI : JetLiftAPI where
  lift hr hδ _ hx _ hj f _ hv he := by
    obtain ⟨y,hy,yj,yv⟩ := hj.lift_aux hr hδ hx (fun _ : True => f) (fun _ => _)
      (fun _ => hv) (fun _ => he)
    exact ⟨y,hy,yj,yv trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

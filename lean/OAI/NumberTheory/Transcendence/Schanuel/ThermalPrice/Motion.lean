module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds

/-! Movement of sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {S X Y : Type} [Finite X] [Nonempty X]

/-- Pay for moving sites. -/
lemma tp_motion [DecidableEq X] (L : Layout S X) (f g : S → Plane) :
    TP ((L.map f).prod (L.map g)) (vec (1 : Matrix X X ℂ))
      (∑ s ∈ L.finite_supp.toFinset, dist (f s) (g s) * bits (L.Leg s)) := by
  have h (s : S) : TP ((L.map f).prod (L.map g))
      (fun p => wire _ ℂ (L.coord s p.1, L.coord s p.2)) (dist (f s) (g s) * bits (L.Leg s)) := by
    apply (tp_wire (f s) (g s) (L.Leg s)).pull
    exact (((L.at_coord s).map f).local_atom.comp (Layout.local_fst _ _)).prod
      (((L.at_coord s).map g).local_atom.comp (Layout.local_snd _ _))
  apply (TP.prod (fun s _ => h s)).congr
  rintro ⟨i,j⟩
  by_cases hij : i = j
  · subst j; simp [wire, vec]
  simp only [vec, Matrix.one_apply, ite_eq_right hij]
  obtain ⟨s,hne⟩ := Function.ne_iff.mp
    ((L.legEquivOn _ Set.Subset.rfl).injective.ne hij)
  exact Finset.prod_eq_zero (L.finite_supp.mem_toFinset.mpr s.2) (ite_eq_right hne)

lemma leg_bits (L : Layout S X) :
    ∑ s ∈ L.finite_supp.toFinset, bits (L.Leg s) = bits X := by
  rw [← Finset.sum_attach]
  let e := L.legEquivOn L.finite_supp.toFinset (by simp)
  rw [Finset.attach_eq_univ, ← bits_pi]
  exact (congrArg (fun n : ℕ => Real.logb 2 n) (Nat.card_congr e.symm))

lemma tp_motion_le [DecidableEq X] (L : Layout S X) (f g : S → Plane)
    {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d) :
    TP ((L.map f).prod (L.map g)) (vec (1 : Matrix X X ℂ)) (d * bits X) := by
  apply (tp_motion L f g).mono
  rw [← leg_bits L, Finset.mul_sum]
  exact Finset.sum_le_sum (fun s hs =>
    mul_le_mul_of_nonneg_right (hd s (by simpa using hs)) (bits_nonneg _))

omit [Nonempty X] in
lemma tp_move_leg [Finite Y] [DecidableEq (X × Y)]
    (L : Layout Plane X) (a b : Plane) :
    TP ((L.prod (Layout.atom a Y)).prod (L.prod (Layout.atom b Y)))
      (vec (1 : Matrix (X × Y) (X × Y) ℂ)) (dist a b * bits Y) := by
  let M := (L.prod (Layout.atom a Y)).prod (L.prod (Layout.atom b Y))
  have hp : TP M (fun p => if p.1.1 = p.2.1 then 1 else 0) 0 :=
    (Layout.pure_eq (L := M) (M := L) (f := fun p => p.1.1) (g := fun p => p.2.1)
       (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.2.1)).tp
  have hq : TP M (fun p => wire _ ℂ (p.1.2,p.2.2)) (dist a b * bits Y) :=
    (tp_wire a b Y).pull (M := M) (f := fun p => (p.1.2,p.2.2)) (fun _ _ _ h => ⟨h.1.2,h.2.2⟩)
  rw [← zero_add (dist a b * _)]
  apply (hp.mul hq).congr
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
  by_cases hi : i = k <;> simp [wire, vec, Matrix.one_apply, hi]

namespace Thermal
variable {t : ℝ} (P : Thermal t)

lemma move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    P.ρ L x ≤ 2 ^ a * P.ρ M x := by
  cases nonempty_fintype X
  simpa using P.kernel h Op.one x

lemma log_move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    |P.log L x - P.log M x| ≤ a * Real.log 2 := by
  have hh {L M : Layout Plane X} (k : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a)
      {y} (hy : y ≠ 0) : P.log L y - P.log M y ≤ a * Real.log 2 := by
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, P.exp_log L hy, P.exp_log M hy,
      mul_comm a, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact P.move k _
  have sym : TP (M.prod L) (vec (1 : Matrix X X ℂ)) a := by
    apply (h.pull (M := M.prod L) (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)).congr
    intro p; simp [vec, Matrix.one_apply, eq_comm]
  by_cases hx : x = 0
  · simp only [hx, log, zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans (abs_sub_le_iff.mpr ⟨hh h one_ne_zero, hh sym one_ne_zero⟩)
  exact abs_sub_le_iff.mpr ⟨hh h hx, hh sym hx⟩

lemma log_motion (L : Layout S X) (f g : S → Plane) {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d)
    (x) :
    |P.log (L.map f) x - P.log (L.map g) x| ≤ d * bits X * Real.log 2 :=
  P.log_move (tp_motion_le L f g hd) x

lemma log_move_leg [Finite Y] [Nonempty Y] (L : Layout Plane X) (a b : Plane) (x) :
    |P.log (L.prod (Layout.atom a Y)) x - P.log (L.prod (Layout.atom b Y)) x| ≤
      dist a b * bits Y * Real.log 2 :=
  P.log_move (tp_move_leg L a b) x

omit P in
lemma continuous_translate_joint {I : Type*} [TopologicalSpace I] {f : I → Thermal t} {z : I → Plane}
    (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun i => (f i).translate (z i)) := by
  apply continuous_iff.mpr
  intro X _ _ L x
  simp only [translate_ρ]
  by_cases hx : x = 0
  · simp [hx, zero, continuous_const]
  suffices c : Continuous (fun i => (f i).log (L.map (z i + ·)) x) by
    simpa only [exp_log _ _ hx] using c.rexp
  rw [continuous_iff_continuousAt]
  intro i
  apply ((continuous_log t (L.map (z i + ·)) x).continuousAt.tendsto.comp
    (hf.tendsto i)).congr_dist
  apply squeeze_zero (fun j => dist_nonneg) (g := fun j => dist (z i) (z j) * bits X * Real.log 2)
  · intro j
    rw [Real.dist_eq]
    exact (f j).log_motion L _ _ (fun s _ => (dist_add_right ..).le) x
  · simpa using ((((tendsto_const_nhds (x := z i)).dist (hz.tendsto i)).mul_const
      (bits X)).mul_const (Real.log 2))

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

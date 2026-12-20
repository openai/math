module

public import Mathlib.Analysis.Normed.Group.Ultra

public import OAI.NumberTheory.RankCircuits.LT.Finite.Shuttle
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader

-- Recover a Haar integral of f by summing over any finite group J
-- mapping onto a finite quotient on which f is defined.
private theorem sample {G H J : Type*} [Group G] [Group H] [Group J] [Fintype J]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Amp G) (mass : A.mass = 1) (inv : ∀ x, Amp.point x * A = A)
    (q : G →* H) (p : J →* H) (hp : Function.Surjective p)
    (lift : J → G) (hl : ∀ i, q (lift i) = p i)
    {f : G → ℂ} (hf : Continuous f)
    (factor : ∀ x y, q x = q y → f x = f y) :
    (Fintype.card J : ℂ) * A f = ∑ i, f (lift i) := by
  have e : (fun x => ∑ i, f (lift i * x)) = (fun _ => ∑ i, f (lift i)) := by
    funext x
    obtain ⟨j,hj⟩ := hp (q x)
    refine Fintype.sum_equiv (Equiv.mulRight j) _ _ (fun i => factor _ _ ?_)
    rw [map_mul, hl, hl, ← hj, ← map_mul]
    rfl
  have z := congrArg (fun g => A g) e
  rw [Amp.eval_const, mass, Amp.eval_sum] at z
  · simpa only [← Amp.point_mul_apply _ A hf, inv, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_mul] using z
  · intro i hi; fun_prop

section
open GL2
variable {R S : Type*} [CommRing R] [CommRing S]
  (s : R →+* R) (t : S →+* S)
  (q : R →+* S)

-- Lift each matrix, fixed if it was fixed.
private theorem able {d : ℕ} (hc : ∀ x, s^[d] x = x)
    (link : Function.Semiconj q s t)
    (onto : Function.Surjective q)
    (unit : IsUnit (d : R))
    (lift_unit : ∀ x, IsUnit (q x) → IsUnit x)
    (X : GL2 S) : ∃ Y : GL2 R, GL2.map q Y = X ∧
      (GL2.map t X = X → GL2.map s Y = Y) := by
  have take (y : S) : ∃ x, q x = y ∧ (t y = y → s x = x) := by
    obtain ⟨x,hx⟩ := onto y
    by_cases h : t y = y
    · let z := ∑ i ∈ Finset.range d, s^[i] x
      let w := (unit.unit⁻¹ : Rˣ) * z
      have dw : d * w = z := Units.mul_inv_cancel_left unit.unit z
      refine ⟨w, (unit.map q).mul_left_cancel ?_, fun _ => unit.mul_left_cancel ?_⟩
      · rw [← map_mul, dw]
        unfold z
        simp only [map_sum, fun i => link.iterate_right i x, hx, Function.iterate_fixed h, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, map_natCast]
      · rw [dw, ← map_natCast s, ← map_mul, dw]
        apply add_right_cancel (b := x)
        conv_rhs => rhs; rw [← hc x]
        unfold z
        rw [← Finset.sum_range_succ (fun i => s^[i] x), Finset.sum_range_succ']
        simp only [map_sum, Function.iterate_succ_apply', Function.iterate_zero_apply]
    · exact ⟨x,hx, fun e => (h e).elim⟩
  choose a qx fix using take
  refine ⟨⟨a X.a, a X.b, a X.c, a X.d, lift_unit _ ?_⟩, ?_, ?_⟩
  · simpa only [map_sub, map_mul, qx] using X.unit
  · exact GL2.ext (qx _) (qx _) (qx _) (qx _)
  · intro h
    exact GL2.ext (fix _ (congrArg GL2.a h)) (fix _ (congrArg GL2.b h))
      (fix _ (congrArg GL2.c h)) (fix _ (congrArg GL2.d h))

private theorem finite_stage [TopologicalSpace R] [IsTopologicalRing R] [Finite S]
    {d : ℕ} (dpos : 0 < d) (hc : ∀ x, s^[d] x = x) (cs : Continuous s)
    (link : Function.Semiconj q s t)
    (onto : Function.Surjective q)
    (unit : IsUnit (d : R))
    (lift_unit : ∀ x, IsUnit (q x) → IsUnit x)
    (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - s^[i] a))
    (A : Amp (GL2 R)) (B : Amp (spool (GL2.map s)))
    (ma : A.mass = 1) (ia : ∀ x, Amp.point x * A = A)
    (mb : B.mass = 1) (ib : ∀ x, Amp.point x * B = B)
    {f : R × R → ℂ} (hf : Continuous f)
    (fin : ∀ x y, Prod.map q q x = Prod.map q q y → f x = f y) :
    B (fun x => f (traceDet x.1)) =
      A (fun x => f (traceDet (bfold (GL2.map s) d x))) := by
  let J := spool (GL2.map t) × GL2 S
  let : Fintype J := Fintype.ofFinite _
  choose lift lifted fixed using able s t q hc link onto unit lift_unit
  let a (j : J) := lift j.2
  let b (j : J) : spool (GL2.map s) := ⟨lift j.1, fixed _ j.1.2⟩

  have per : ∀ x, t^[d] x = x := by
    rintro x; obtain ⟨x,rfl⟩ := onto x
    rw [← link.iterate_right d, hc]
  have sep' : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - t^[i] a) := by
    intro i hi
    obtain ⟨x,h⟩ := sep i hi
    exact ⟨q x, by rw [← link.iterate_right i, ← map_sub]; exact h.map q⟩
  have locality' : ∀ x y : S, IsUnit (x+y) → IsUnit x ∨ IsUnit y := by
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [← map_add]
    intro h
    exact (locality x y (lift_unit _ h)).imp (·.map q) (·.map q)
  obtain ⟨π,hπ⟩ := loom t dpos per locality' sep'

  let qB : spool (GL2.map s) →* spool (GL2.map t) :=
    MonoidHom.codRestrict ((GL2.map q).comp (spool _).subtype) _ (by
      intro x
      change GL2.map t (GL2.map q x.val) = GL2.map q x.val
      calc
        _ = GL2.map q (GL2.map s x.val) := by
          ext <;> exact (link _).symm
        _ = _ := congrArg (GL2.map q) x.property)
  have cfa : Continuous (fun x => f (traceDet (bfold (GL2.map s) d x))) := by fun_prop
  have cfb : Continuous (fun x : spool (GL2.map s) => f (traceDet x.val)) := by fun_prop

  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := J)))
  rw [sample (J := J) A ma ia (GL2.map q) (.snd _ _) (fun y => ⟨(1,y),rfl⟩) a
        (fun _ => lifted _) cfa,
      sample (J := J) B mb ib qB (.fst _ _) (fun x => ⟨(x,1),rfl⟩) b
        (fun _ => Subtype.ext (lifted _)) cfb]
  · refine Fintype.sum_equiv π _ _ fun i => fin _ _ ?_
    unfold a b
    rw [← traceDet_map, ← traceDet_map, glmap_bfold _ q link]
    simp only [lifted]
    exact (hπ i).symm
  · intro x y e
    refine fin _ _ ?_
    rw [← traceDet_map, ← traceDet_map]
    exact congrArg traceDet (congrArg Subtype.val e)
  · intro x y e
    refine fin _ _ ?_
    rw [← traceDet_map, ← traceDet_map, glmap_bfold _ q link, glmap_bfold _ q link, e]

end

-- SW by uniformly coarse tests
private theorem amp_coarse {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (A B : Amp X)
    (h : ∀ f : X → ℂ, Continuous f → ∀ r : ℝ, 0 < r →
      (∀ x y, dist x y < r → f x = f y) → A f = B f) :
    A = B := by
  let P (f : X → ℂ) := ∃ r > 0, ∀ x y, dist x y < r → f x = f y
  have T : Amp.Tests P := by
    constructor
    · rintro f ⟨r,hr,p⟩
      exact Metric.continuous_iff.mpr (fun x ε e => ⟨r,hr,fun y h' => by
        rw [p y x h', dist_self]; exact e⟩)
    · exact ⟨1, one_pos, fun _ _ _ => rfl⟩
    · rintro f g ⟨r,hr,p⟩ ⟨s,hs,q⟩
      exact ⟨min r s, lt_min hr hs, fun x y h' =>
        congrArg₂ _ (p x y (lt_min_iff.mp h').1) (q x y (lt_min_iff.mp h').2)⟩
    · rintro f ⟨r,hr,p⟩
      exact ⟨r,hr,fun x y h' => congrArg star (p x y h')⟩
  refine T.ext_amp ?_ ?_
  · intro x y he
    by_contra hne
    let f (z : X) : ℂ := if dist z y < dist x y then 1 else 0
    have ok : P f := by
      refine ⟨_, dist_pos.mpr hne, fun z w zw => ?_⟩
      have e : dist z y < dist x y ↔ dist w y < dist x y :=
        ⟨fun l => (dist_triangle_max w z y).trans_lt (max_lt (by rwa [dist_comm]) l),
         fun l => (dist_triangle_max z w y).trans_lt (max_lt zw l)⟩
      simp only [f, e]
    simpa [f, hne] using he f ok
  · intro f p
    have c := T.cont p
    obtain ⟨r,hr,z⟩ := p
    exact h f c r hr z

/-- The integral-unit compact matching. -/
theorem compact_loom {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [CompactSpace R]
    (ball : ∀ x : R, ‖x‖ ≤ 1)
    (locality : ∀ x : R, IsUnit x ↔ ‖x‖ = 1)
    (s : R →+* R) (isom : Isometry s) {d : ℕ} (dpos : 0 < d)
    (hc : ∀ x, s^[d] x = x)
    (unit : IsUnit (d : R))
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - s^[i] a))
    (A : Amp (GL2 R)) (B : Amp (spool (GL2.map s)))
    (ma : A.mass = 1) (ia : ∀ x, Amp.point x * A = A)
    (mb : B.mass = 1) (ib : ∀ x, Amp.point x * B = B) :
    B.push (fun x => traceDet x.1) =
      A.push (fun x => traceDet (bfold (GL2.map s) d x)) := by
  have : IsUltrametricDist (R × R) := ⟨fun x y z => by
    simp only [Prod.dist_eq]
    rw [max_max_max_comm (dist x.1 y.1)]
    exact max_le_max (dist_triangle_max ..) (dist_triangle_max ..)⟩
  have cs := isom.continuous
  refine amp_coarse _ _ fun f hf r hr coarse => ?_
  rw [Amp.push_apply _ (by fun_prop) hf, Amp.push_apply _ (by fun_prop) hf]

  -- The test factors through a finite quotient ring
  let r' := min 1 r
  have r'pos : 0 < r' := lt_min one_pos hr
  let I : Ideal R :=
    { carrier := {x | ‖x‖ < r'}
      add_mem' := fun {x y} xh yh =>
        (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt xh yh)
      zero_mem' := by simpa
      smul_mem' := fun a x xh =>
        (norm_mul_le a x).trans_lt ((mul_le_of_le_one_left (norm_nonneg x) (ball a)).trans_lt xh) }
  let q := Ideal.Quotient.mk I
  let t : R ⧸ I →+* R ⧸ I :=
    Ideal.Quotient.lift I (q.comp s) (by
      intro x xh
      change q (s x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖s x‖ < _
      simpa only [isom.norm_map_of_map_zero (map_zero s)] using (show ‖x‖ < r' from xh))
  have : Finite (R ⧸ I) :=
    AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup
      (isOpen_lt continuous_norm continuous_const)
  have link : Function.Semiconj q s t := fun x => by rfl

  have loc (x y : R) : IsUnit (x+y) → IsUnit x ∨ IsUnit y := by
    simp only [locality]
    intro h
    rcases le_max_iff.mp (h ▸ IsUltrametricDist.norm_add_le_max x y) with l | l
    · exact .inl ((ball x).antisymm l)
    · exact .inr ((ball y).antisymm l)
  refine finite_stage s t q dpos hc cs link Ideal.Quotient.mk_surjective unit ?_ loc sep
    A B ma ia mb ib hf ?_
  · intro x hx
    obtain ⟨y',hy⟩ := hx.exists_right_inv
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y'
    have small : ‖1 - x*y‖ < r' :=
      Ideal.Quotient.eq.mp (show q 1 = q (x*y) by rw [map_mul, map_one]; exact hy.symm)
    rcases loc (x*y) (1-x*y) (by simp) with h | h
    · exact (IsUnit.mul_iff.mp h).1
    · exact ((lt_min_iff.mp small).1.ne ((locality _).mp h)).elim
  · intro x y he
    refine coarse _ _ (lt_of_lt_of_le ?_ (min_le_right 1 _))
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (Ideal.Quotient.eq.mp (congrArg Prod.fst he))
      (Ideal.Quotient.eq.mp (congrArg Prod.snd he))

end Threader

end OAI.NumberTheory.RankCircuits.LT

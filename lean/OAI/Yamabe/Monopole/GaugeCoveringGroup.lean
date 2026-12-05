module

public import OAI.Yamabe.Monopole.QuaternionConnected

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-- Product of the three simply connected simple factors and an honest
circle. Maps by finite central quotient onto the effective gauge group. -/
def CoveringGaugeGroup := (Fin 3 → Sp1) × Circle

namespace CoveringGaugeGroup

instance : Group CoveringGaugeGroup := inferInstanceAs (Group ((Fin 3 → Sp1) × Circle))
instance : MetricSpace CoveringGaugeGroup :=
  inferInstanceAs (MetricSpace ((Fin 3 → Sp1) × Circle))
instance : IsTopologicalGroup CoveringGaugeGroup :=
  inferInstanceAs (IsTopologicalGroup ((Fin 3 → Sp1) × Circle))
instance : CompactSpace CoveringGaugeGroup :=
  inferInstanceAs (CompactSpace ((Fin 3 → Sp1) × Circle))
instance : MeasurableSpace CoveringGaugeGroup :=
  inferInstanceAs (MeasurableSpace ((Fin 3 → Sp1) × Circle))
instance : BorelSpace CoveringGaugeGroup :=
  inferInstanceAs (BorelSpace ((Fin 3 → Sp1) × Circle))
instance : PathConnectedSpace CoveringGaugeGroup :=
  inferInstanceAs (PathConnectedSpace ((Fin 3 → Sp1) × Circle))

def equiv : CoveringGaugeGroup ≃* (Fin 3 → Sp1) × Circle :=
  MulEquiv.refl ((Fin 3 → Sp1) × Circle)

theorem isometry_equiv : Isometry equiv := fun _ _ => rfl

def mk (g : Fin 3 → Sp1) (c : Circle) : CoveringGaugeGroup := (g, c)

def pr (i : Fin 3) : CoveringGaugeGroup →* Sp1 where
  toFun g := (equiv g).1 i
  map_one' := rfl
  map_mul' _ _ := rfl

def last : CoveringGaugeGroup →* Circle where
  toFun g := (equiv g).2
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem pr_mk (g : Fin 3 → Sp1) (c : Circle) (i : Fin 3) :
    pr i (mk g c) = g i := rfl

@[simp] theorem last_mk (g : Fin 3 → Sp1) (c : Circle) :
    last (mk g c) = c := rfl

@[simp] theorem mk_pr_last (g : CoveringGaugeGroup) :
    mk (fun i => pr i g) (last g) = g := rfl

theorem mk_one : mk (fun _ => 1) 1 = 1 := rfl

@[ext (iff := false)] theorem ext {g h : CoveringGaugeGroup}
    (pr_eq : ∀ i, pr i g = pr i h) (last_eq : last g = last h) : g = h :=
  equiv.injective (Prod.ext (funext pr_eq) last_eq)

theorem equiv_apply (g : CoveringGaugeGroup) : equiv g = (fun i => pr i g, last g) := rfl

@[simp] theorem equiv_symm_apply (g : (Fin 3 → Sp1) × Circle) :
    equiv.symm g = mk g.1 g.2 := rfl

theorem pr_surjective (i : Fin 3) : Function.Surjective (pr i) := fun a =>
  ⟨mk (fun _ => a) 1, rfl⟩

theorem last_surjective : Function.Surjective last := fun c =>
  ⟨mk (fun _ => 1) c, rfl⟩

def incl (i : Fin 3) : Sp1 →* CoveringGaugeGroup where
  toFun a := mk (fun j => if j = i then a else 1) 1
  map_one' := by simp [mk_one]
  map_mul' a b := by
    apply ext
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp

def circle : Circle →* CoveringGaugeGroup where
  toFun c := mk (fun _ => 1) c
  map_one' := rfl
  map_mul' a b := by
    apply ext <;> simp

@[simp] theorem pr_incl (j i : Fin 3) (a : Sp1) :
    pr j (incl i a) = if j = i then a else 1 := rfl
@[simp] theorem last_incl (i : Fin 3) (a : Sp1) :
    last (incl i a) = 1 := rfl

@[simp] theorem pr_circle (j : Fin 3) (c : Circle) :
    pr j (circle c) = 1 := rfl
@[simp] theorem last_circle (c : Circle) :
    last (circle c) = c := rfl

theorem incl_injective (i : Fin 3) : Function.Injective (incl i) :=
  (show Function.LeftInverse (pr i) (incl i) from fun _ => by simp).injective

theorem circle_injective : Function.Injective circle :=
  (show Function.LeftInverse last circle from last_circle).injective

theorem commute_incl (g : CoveringGaugeGroup) (i : Fin 3) (a : Sp1)
    (ha : Commute (pr i g) a) : Commute g (incl i a) := by
  apply ext
  · intro j
    by_cases h : j = i
    · simpa [h] using ha.eq
    · simp [h]
  · simp

theorem commute_circle (g : CoveringGaugeGroup) (c : Circle) : Commute g (circle c) := by
  apply ext
  · simp
  · simp [mul_comm (last g)]

@[fun_prop] theorem continuous_pr (i : Fin 3) : Continuous (pr i) :=
  (continuous_apply i).comp isometry_equiv.continuous.fst

@[fun_prop] theorem continuous_last : Continuous last :=
  isometry_equiv.continuous.snd

@[fun_prop] theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {g : X → Fin 3 → Sp1} {c : X → Circle} (hg : Continuous g) (hc : Continuous c) :
    Continuous (fun x => mk (g x) (c x)) :=
  isometry_equiv.isEmbedding.continuous_iff.mpr (hg.prodMk hc)

theorem dist_le_iff (g h : CoveringGaugeGroup) (r : ℝ) :
    dist g h ≤ r ↔
      (∀ i, dist (pr i g) (pr i h) ≤ r) ∧ dist (last g) (last h) ≤ r := by
  by_cases hr : 0 ≤ r
  · rw [← isometry_equiv.dist_eq, Prod.dist_eq, max_le_iff, dist_pi_le_iff hr]
    rfl
  · exact iff_of_false (fun h' => hr (dist_nonneg.trans h'))
      (fun h' => hr (dist_nonneg.trans h'.2))

theorem dist_pr_le (i : Fin 3) (g h : CoveringGaugeGroup) :
    dist (pr i g) (pr i h) ≤ dist g h :=
  ((dist_le_iff _ _ _).mp le_rfl).1 _

theorem dist_last_le (g h : CoveringGaugeGroup) :
    dist (last g) (last h) ≤ dist g h :=
  ((dist_le_iff _ _ _).mp le_rfl).2

instance : IsIsometricSMul CoveringGaugeGroup CoveringGaugeGroup := ⟨fun k => by
  rw [isometry_iff_dist_eq]
  intro g h
  apply eq_of_forall_ge_iff
  intro r
  simp only [dist_le_iff, smul_eq_mul, map_mul, dist_mul_left]⟩

instance : IsIsometricSMul CoveringGaugeGroupᵐᵒᵖ CoveringGaugeGroup := ⟨fun k => by
  rw [isometry_iff_dist_eq]
  intro g h
  change dist (g * k.unop) (h * k.unop) = dist g h
  apply eq_of_forall_ge_iff
  intro r
  simp only [dist_le_iff, map_mul, dist_mul_right]⟩

end CoveringGaugeGroup

end Yamabe.Monopole

end

end

end OAI

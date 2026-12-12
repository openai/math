import OAI.Topology.AlexanderSpanier.MayerVietoris

/-!
Continuous Boolean functions distinguish quasicomponents. Counting these functions recovers the
zeroth Betti number on compact sets of finite cohomology.
-/

namespace OAI.Topology.AlexanderSpanier

open scoped Classical
noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)

variable {X : Type} [TopologicalSpace X] {K V : Set X}

namespace Quasicomponent

abbrev evaluations (K : Set X) (x : K) : BoolMap K → Bool := fun g => g x

abbrev Space (K : Set X) := Set.range (evaluations K)

def mk (K : Set X) (x : K) : Space K := ⟨_, mem_range_self x⟩

lemma mk_surjective : Function.Surjective (mk K) := by
  rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

instance [Finite (BoolMap K)] : Finite (Space K) := Set.Finite.to_subtype (Set.toFinite _)

instance [Finite (BoolMap K)] : Fintype (Space K) := Fintype.ofFinite _

instance [Finite (BoolMap K)] : DiscreteTopology (Space K) := by infer_instance

lemma continuous_mk : Continuous (mk K) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun g => g.continuous

section
variable [Finite (BoolMap K)]

def boolMapEquiv : BoolMap K ≃ (Space K → Bool) where
  toFun g i := i.val g
  invFun s := ⟨s ∘ mk K, continuous_of_discreteTopology.comp continuous_mk⟩
  left_inv g := rfl
  right_inv f := funext fun x => by
    obtain ⟨x, rfl⟩ := mk_surjective x
    rfl

@[simp] lemma boolMapEquiv_mk (g : BoolMap K) (x : K) : boolMapEquiv g (mk K x) = g x := rfl

end

/-- Map on quasi-components induced by a larger land. -/
def inclusion (i : V ⊆ K) (x : Space V) : Space K :=
  mk K ⟨((mk_surjective x).choose).val, i ((mk_surjective x).choose).prop⟩

lemma inclusion_val (i : V ⊆ K) (x : Space V) :
    (inclusion i x).val = fun g => x.val (g.comp ⟨Set.inclusion i, continuous_inclusion i⟩) := by
  let t : V := (mk_surjective x).choose
  funext g
  change g ⟨t.val, _⟩ = x.val _
  exact congrArg (fun y : Space V => y.val (g.comp
      ⟨Set.inclusion i, continuous_inclusion i⟩)) ((mk_surjective x).choose_spec)

@[simp] lemma inclusion_mk (i : V ⊆ K) (x : V) :
    inclusion i (mk V x) = mk K (Set.inclusion i x) :=
  Subtype.ext (inclusion_val ..)

/-- Restriction of colors. -/
@[simp] lemma boolMapEquiv_restrict [Finite (BoolMap K)] [Finite (BoolMap V)] (i : V ⊆ K)
    (g : BoolMap K) :
    boolMapEquiv (BoolMap.restrict g i) = boolMapEquiv g ∘ inclusion i := by
  funext t
  obtain ⟨x, rfl⟩ := mk_surjective t
  rw [boolMapEquiv_mk, Function.comp_apply, inclusion_mk, boolMapEquiv_mk]
  exact BoolMap.extend_apply g (i x.prop)

/-- A boundary color extends iff matching components carry the same value. -/
lemma extends_iff [Finite (BoolMap K)] [Finite (BoolMap V)] (i : V ⊆ K) (g : BoolMap V) :
    (∃ f : BoolMap K, BoolMap.restrict f i = g) ↔
      ∀ x y, inclusion i x = inclusion i y → boolMapEquiv g x = boolMapEquiv g y := by
  classical
  constructor
  · rintro ⟨f, rfl⟩ x y e; rw [boolMapEquiv_restrict]; simp [e]
  intro w
  let c : Space K → Bool :=
    fun a => if h : a ∈ Set.range (inclusion i) then boolMapEquiv g h.choose else false
  refine ⟨boolMapEquiv.symm c, boolMapEquiv.injective ?_⟩
  rw [boolMapEquiv_restrict]
  ext z
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  dsimp only [c]
  split_ifs with h
  exacts [w _ _ h.choose_spec, (h (mem_range_self _)).elim]

lemma card_boolMap [Finite (BoolMap K)] : Nat.card (BoolMap K) = 2^Fintype.card (Space K) := by
  rw [Nat.card_congr boolMapEquiv, Nat.card_eq_fintype_card]
  simp

lemma card_eq_betti [MetrizableSpace X] {n} [Finite (BoolMap K)] (t : IsCompact K)
    (e : FiniteBelow K n) :
   Fintype.card (Space K) = b0 K :=
 Nat.pow_right_injective (by omega) (card_boolMap (K := K)|>.symm |>.trans (BoolMap.card t e))

end Quasicomponent

end

end OAI.Topology.AlexanderSpanier

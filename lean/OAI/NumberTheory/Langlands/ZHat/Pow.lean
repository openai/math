module

public import OAI.NumberTheory.Langlands.ZHatBasic

import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Profinite powers

For a profinite group `G`, build continuous exponentiation by profinite integers.
We describe its graph by finite quotients; existence follows by density of natural
exponents, uniqueness by separation.
-/

noncomputable section

open Multiplicative

namespace OAI.NumberTheory.Langlands.ZHat

section Aux

private theorem closed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {p : X → Y → Prop} (h : IsClosed {z : X × Y | p z.1 z.2}) :
    IsClosed {x | ∃ y, p x y} := by
  have e : {x | ∃ y, p x y} = Prod.fst '' {z : X × Y | p z.1 z.2} := by
    ext
    simp
  exact e.symm ▸ isClosedMap_fst_of_compactSpace _ h

end Aux

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

private def Graph (g : G) (z : ZHat) (y : G) : Prop :=
  ∀ N : OpenNormalSubgroup G, (y : G ⧸ N.toSubgroup) =
    (g : G ⧸ N.toSubgroup) ^ (toZMod (Nat.card (G ⧸ N.toSubgroup)) z).val

private theorem graph_nat (g : G) (n : ℕ) : Graph g n (g ^ n) := by
  intro N
  rw [map_natCast, ZMod.val_natCast, QuotientGroup.mk_pow]
  generalize (g : G ⧸ N.toSubgroup) = x
  conv_lhs => rw [← Nat.mod_add_div n (Nat.card (G ⧸ N.toSubgroup))]
  rw [pow_add, pow_mul, pow_card_eq_one', one_pow, mul_one]

private theorem graph_closed {X : Type*} [TopologicalSpace X] {g y : X → G} {z : X → ZHat}
    (hg : Continuous g) (hz : Continuous z) (hy : Continuous y) :
    IsClosed {x | Graph (g x) (z x) (y x)} := by
  simp only [Graph, Set.ofPred_forall]
  refine isClosed_iInter fun N ↦ isClosed_eq (QuotientGroup.continuous_mk.comp hy) ?_
  have c : Continuous (fun p : (G ⧸ N.toSubgroup) × ZMod (Nat.card (G ⧸ N.toSubgroup)) ↦
      p.1 ^ p.2.val) := continuous_of_discreteTopology
  exact c.comp ((QuotientGroup.continuous_mk.comp hg).prodMk ((continuous_toZMod _).comp hz))

private theorem graph_exists (g : G) (z : ZHat) : ∃ y, Graph g z y :=
  denseRange_natCast.induction_on z
    (closed_exists (graph_closed continuous_const continuous_fst continuous_snd))
    (fun n ↦ ⟨_, graph_nat g n⟩)

private def pw (g : G) (z : ZHat) : G := (graph_exists g z).choose

variable [TotallyDisconnectedSpace G]

private theorem graph_iff {g : G} {z : ZHat} {y : G} : Graph g z y ↔ pw g z = y := by
  have hp : Graph g z (pw g z) := (graph_exists g z).choose_spec
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hp⟩
  apply div_eq_one.mp
  by_contra hn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl (show (1 : G) ∉ ({pw g z / y} : Set G) from Ne.symm hn)
  have hm : pw g z / y ∈ N.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_div, hp N, hy N, div_self']
  exact hN hm rfl

private theorem continuous_pw {X : Type*} [TopologicalSpace X] {g : X → G} {z : X → ZHat}
    (hg : Continuous g) (hz : Continuous z) : Continuous (fun x ↦ pw (g x) (z x)) := by
  refine continuous_iff_isClosed.mpr fun t ht ↦ ?_
  have h : IsClosed {x | ∃ y, Graph (g x) (z x) y ∧ y ∈ t} :=
    closed_exists ((graph_closed (hg.comp continuous_fst) (hz.comp continuous_fst)
      continuous_snd).inter (ht.preimage continuous_snd))
  simpa only [graph_iff, exists_eq_left', Set.preimage] using h

private theorem pw_nat (g : G) (n : ℕ) : pw g n = g ^ n := graph_iff.mp (graph_nat g n)

private theorem pw_add (g : G) (x y : ZHat) : pw g (x + y) = pw g x * pw g y := by
  refine denseRange_natCast.induction_on₂ ?_ ?_ x y
  · exact isClosed_eq (continuous_pw continuous_const (continuous_fst.add continuous_snd))
      ((continuous_pw continuous_const continuous_fst).mul
        (continuous_pw continuous_const continuous_snd))
  · intro m n
    simp only [← Nat.cast_add, pw_nat, pow_add]

public section

/-- Continuous exponentiation by profinite integers. -/
def pow (g : G) : Multiplicative ZHat →ₜ* G where
  toFun z := pw g z.toAdd
  map_one' := by simpa using pw_nat g 0
  map_mul' x y := pw_add g x.toAdd y.toAdd
  continuous_toFun := continuous_pw continuous_const continuous_id

@[simp] theorem pow_natCast (g : G) (n : ℕ) : pow g (ofAdd (n : ZHat)) = g ^ n :=
  pw_nat _ _

@[simp] theorem pow_one (g : G) : pow g (ofAdd (1 : ZHat)) = g := by
  simpa using pow_natCast g 1

@[simp] theorem pow_intCast (g : G) (n : ℤ) : pow g (ofAdd (n : ZHat)) = g ^ n := by
  have h : ofAdd (n : ZHat) = ofAdd (1 : ZHat) ^ n := by
    exact congrArg ofAdd (show (n : ZHat) = n • (1 : ZHat) by simp)
  rw [h, map_zpow, pow_one]

theorem continuous_pow {X : Type*} [TopologicalSpace X] {g : X → G}
    {z : X → Multiplicative ZHat} (hg : Continuous g) (hz : Continuous z) :
    Continuous (fun x ↦ pow (g x) (z x)) := continuous_pw hg hz

theorem map_pow {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (g : G) (z : Multiplicative ZHat) :
    f (pow g z) = pow (f g) z := by
  have h : Continuous (ofAdd : ZHat → _) := continuous_id
  refine denseRange_natCast.induction_on (p := fun x ↦ f (pow g (ofAdd x)) = pow (f g) (ofAdd x))
    z.toAdd (isClosed_eq (f.continuous.comp ((pow g).continuous.comp h))
      ((pow (f g)).continuous.comp h)) ?_
  intro
  rw [pow_natCast, pow_natCast, _root_.map_pow]

end

end OAI.NumberTheory.Langlands.ZHat

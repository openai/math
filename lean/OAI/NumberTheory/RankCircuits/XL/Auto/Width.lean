module

public import OAI.NumberTheory.RankCircuits.XL.Auto.WidthAPI
public import OAI.NumberTheory.RankCircuits.XL.Auto.Components
public import OAI.NumberTheory.RankCircuits.XL.Auto.Edge

/-!
# Width via edges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Symb

open scoped OnePoint

section

variable {W : Type*} [AddCommGroup W]

def edge (k : KA) : Symb W →+ W :=
  (Paths.eval ((0 : ℚ) : P) ∞).comp (Sect.eval (ig k))

lemma edge_apply (s : Symb W) (k : KA) :
    edge k s = s (ig k) ((0 : ℚ) : P) ∞ := rfl

lemma at_edge (s : Symb W) (k : KA) (γ : SG) :
    s (ig k) (sgQ γ • ((0 : ℚ) : P)) (sgQ γ • (∞ : P)) =
      edge ((sgK γ)⁻¹ * k) s := by
  symm
  rw [edge_apply, ← Symb.eqv s (sgQ γ), irat_sgQ, ← map_mul, mul_inv_cancel_left]

lemma ext_edge {s t : Symb W} (h : ∀ k, edge k s = edge k t) : s = t :=
  Sect.ext_ka fun k => Paths.ext_edge fun γ => by rw [at_edge,at_edge,h]

lemma finite_edge_tests {L : Level} (h : L.Good) :
    ∃ K : Finset KA, ∀ s t : Symb W, Fixed L s → Fixed L t →
      (∀ k ∈ K, edge k s = edge k t) → s = t := by
  obtain ⟨N,i,m⟩ := h.exists_full
  have : NeZero N := ⟨i⟩
  choose k e using KA.res_surjective N
  have f := Set.finite_range k
  refine ⟨f.toFinset, fun s t hs ht g => ext_edge fun j => ?_⟩
  rw [edge_apply,edge_apply,
    ← (hs.mono m).of_res (e (KA.res N j)), ← (ht.mono m).of_res (e (KA.res N j))]
  exact g _ (f.mem_toFinset.mpr ⟨_,rfl⟩)

lemma finite_of_edge {L : Level} (h : L.Good) {U : Set W} (u : U.Finite) :
    {s : Symb W | Fixed L s ∧ ∀ k, edge k s ∈ U}.Finite := by
  obtain ⟨K,m⟩ := finite_edge_tests (W := W) h
  have : Finite U := u
  apply Finite.of_injective (β := K → U) (fun s k => ⟨_,s.property.2 k⟩)
  intro s t e
  exact Subtype.ext (m _ _ s.property.1 t.property.1
    (fun k hk => congrArg Subtype.val (congrFun e ⟨k,hk⟩)))

end

lemma torsion (p : Primes) (s : Symb (Divs p)) :
    ∀ᶠ n : ℕ in atTop, (p.val ^ n : ℕ) • s = 0 := by
  obtain ⟨N,_,h⟩ := exists_fixed_full s
  obtain ⟨K,e⟩ := finite_edge_tests (W := Divs p) (Level.good_full N)
  have m (k : KA) : ∀ᶠ n : ℕ in atTop, (p.val ^ n : ℕ) • edge k s = 0 := by
    obtain ⟨i,t⟩ := Divs.torsion p (edge k s)
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [← Nat.sub_add_cancel hn, pow_add, mul_smul,t,smul_zero]
  filter_upwards [K.eventually_all.mpr (fun k _ => m k)] with n c
  exact e _ _ (h.smul _) Fixed.zero (fun k hk => by rw [map_nsmul,c k hk,map_zero])

lemma finite_torsion (p : Primes) {L : Level} (h : L.Good) (n : ℕ) :
    {s : Symb (Divs p) | Fixed L s ∧ (p.val ^ n : ℕ) • s = 0}.Finite :=
  (finite_of_edge h (Divs.finite_torsion p n)).subset fun s m =>
    ⟨m.1, fun k => show (_ : ℕ) • edge k s = 0 by rw [← map_nsmul,m.2,map_zero]⟩

end Symb

theorem width : Width where
  torsion_symbol p s := (Symb.torsion p s).exists
  finite_symbol := Symb.finite_torsion

end OAI.NumberTheory.RankCircuits.XL.Auto

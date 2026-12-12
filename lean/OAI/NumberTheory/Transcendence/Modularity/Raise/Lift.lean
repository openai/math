module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Incidence
public import OAI.NumberTheory.Transcendence.Modularity.Raise.Spectrum
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSmooth

/-!
# Equivariant integral lifting

Split, up to the auxiliary gap operator, the incidence map integrally,
equivariantly under the away part of a large subgroup H.

First choose preimages of vertex delta functions equivariantly, then
interpolate and extend the operator to all forms (by averaging first).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

private lemma equivariant {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ G V) (A : Subgroup G) (d : I → V)
    (good : I → V → Prop)
    (ex : ∀ i, ∃ v, good i v)
    (act : ∀ g ∈ A, ∀ {i j}, r g (d i) = d j → ∀ {v}, good i v → good j (r g v))
    (stab : ∀ g ∈ A, ∀ {i}, r g (d i) = d i → ∀ {v}, good i v → r g v = v) :
    ∃ f : I → V, (∀ i, good i (f i)) ∧
      ∀ g ∈ A, ∀ {i j}, r g (d i) = d j → r g (f i) = f j := by
  have inv g v : r g⁻¹ (r g v) = v := by rw [← Module.End.mul_apply, ← map_mul]; simp
  let s : Setoid I :=
    { r := fun i j => ∃ g ∈ A, r g (d i) = d j
      iseqv := by
        refine ⟨fun _ => ⟨1, A.one_mem, by simp⟩, ?_, ?_⟩
        · rintro _ _ ⟨g, h, e⟩; exact ⟨_, A.inv_mem h, by rw [← e, inv]⟩
        · rintro _ _ _ ⟨g, h, e⟩ ⟨g', h', e'⟩
          exact ⟨_, A.mul_mem h' h, by rw [map_mul, Module.End.mul_apply, e, e']⟩ }
  let rep (i) := (Quotient.mk s i).out
  have key (i) : ∃ g ∈ A, r g (d (rep i)) = d i :=
    Quotient.exact (s := s) (Quotient.out_eq _)
  choose a m e using key
  choose v hv using ex
  refine ⟨fun i => r (a i) (v (rep i)), fun i => act _ (m i) (e i) (hv _), ?_⟩
  intro g hg i j eq
  have ij : rep i = rep j := congrArg Quotient.out (Quotient.sound ⟨g, hg, eq⟩)
  apply (Function.LeftInverse.injective (show Function.LeftInverse (r _) (r (a j)⁻¹) from inv _))
  rw [inv, ← ij]
  have prod x : r (a j)⁻¹ (r g (r (a i) x)) = r ((a j)⁻¹ * (g * a i)) x := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  rw [prod]
  refine stab _ (A.mul_mem (A.inv_mem (m j)) (A.mul_mem hg (m i))) ?_ (hv _)
  rw [← prod, e, eq, ← e j, inv, ij]

variable {D : Definite S} {J H : Subgroup (DAd S)}

structure Stage (D : Definite S) (h : q ∉ S) (k : r ∉ S)
    (J H : Subgroup (DAd S)) : Prop where
  odd : Odd S.card
  raise : Full h J
  aux : Full k J
  bigAux : Full k H
  neat : Neat (Space D) H
  sub : J ≤ H
  normal : away q H ≤ Subgroup.normalizer (J : Set (DAd S))

def Respects (q : Primes) (H : Subgroup (DAd S)) (F : Module.End ℂ D.aut) : Prop :=
  ∀ g ∈ away q H, ∀ v, F (D.aut.ρ g v) = D.aut.ρ g (F v)

def Preimage (h : q ∉ S) (k : r ∉ S) (J : Subgroup (DAd S)) (c : Bool → ℂ) (x v : D.aut) : Prop :=
  v ∈ D.aut.Fixed (edge q J) ∧ ∀ b, bd D.aut h b v = c b • gap D.aut k x

variable {h : q ∉ S} {k : r ∉ S}

namespace Stage

variable (s : Stage D h k J H)
include s

private lemma conj_mem {g} (hg : g ∈ away q H) {u} (hu : u ∈ J) :
    g⁻¹ * u * g ∈ J := by
  simpa using (Subgroup.mem_normalizer_iff.mp
    (s.normal ((away q H).inv_mem hg)) u).mp hu

omit s in
private lemma transport {J : Subgroup (DAd S)} {g}
    (hg : ∀ u ∈ J, g⁻¹ * u * g ∈ J)
    {v : D.aut} (hv : v ∈ D.aut.Fixed J) : D.aut.ρ g v ∈ D.aut.Fixed J := by
  refine D.aut.mem_Fixed.mpr fun u hu => ?_
  rw [← Module.End.mul_apply, ← map_mul,
      show u * g = g * (g⁻¹ * u * g) by simp [← mul_assoc],
      map_mul, Module.End.mul_apply, D.aut.mem_Fixed.mp hv _ (hg u hu)]

lemma vertex {g} (hg : g ∈ away q H) {x : D.aut} (hx : x ∈ D.aut.Fixed J) :
    D.aut.ρ g x ∈ D.aut.Fixed J :=
  transport (fun _ => s.conj_mem hg) hx

lemma acts [Hecke] {g} (hg : g ∈ away q H) {c x v}
    (hx : x ∈ D.aut.Fixed J) (hv : Preimage h k J c x v) :
    Preimage h k J c (D.aut.ρ g x) (D.aut.ρ g v) := by
  refine ⟨transport (J := edge q J) (fun u hu => ⟨s.conj_mem hg hu.1, ?_⟩) hv.1, fun b => ?_⟩
  · change DAd.split S q _ ∈ I q
    have e : DAd.split S q g = 1 := hg.2
    rw [map_mul, map_mul, map_inv, e, inv_one, one_mul, mul_one]
    exact hu.2
  · rw [← (local_away h D.aut hg.2).map_bd, hv.2, map_smul,
        s.bigAux.gap_comm hg.1 (s.aux.vertex.mp hx).1]

lemma stabilizer {g} (hg : g ∈ away q H) {t : Points D J}
    (fix : D.aut.ρ g (delta s.raise.co t) = delta s.raise.co t) :
    g ∈ edge q J := by
  obtain ⟨x, rfl⟩ := Orb.mk_surjective t
  have e : unit (Orb.mk J x) (Orb.mk J (g⁻¹ • x)) = unit (Orb.mk J x) (Orb.mk J x) :=
    congrArg (B.eval x) fix
  have orb : Orb.mk J (g⁻¹ • x) = Orb.mk J x := by simpa [unit] using e
  have m := (s.neat.slot s.sub x H.one_mem hg.1).mp (by simpa using orb.symm)
  rw [inv_one, one_mul] at m
  exact away_edge J ⟨m, hg.2⟩

variable [Definite.Theory] [JLSS] [ProductTheory] [Packets] [JLResult] [Theory]

lemma choice {c : Bool → ℂ} (ic : ∀ b, Integral p (c b)) :
    ∃ f : Points D J → D.aut,
      (∀ i, Preimage h k J c (delta s.raise.co i) (f i) ∧ Whole p (f i)) ∧
      ∀ g ∈ away q H, ∀ {i j},
        D.aut.ρ g (delta s.raise.co i) = delta s.raise.co j → D.aut.ρ g (f i) = f j := by
  refine equivariant D.aut.ρ (away q H) (delta s.raise.co)
    (fun i v => Preimage h k J c (delta s.raise.co i) v ∧ Whole p v) ?_ ?_ ?_
  · intro i
    obtain ⟨w, hw, e⟩ := gap_preimage s.odd s.raise s.aux (fixed_delta s.raise.co i) c
    obtain ⟨x, hx, ix, b⟩ := whole_preimage (p := p) s.raise (s.neat.shrink s.sub) hw
      (fun b => by
        rw [e]
        exact ((bounded_gap k).whole (whole_delta _ _)).smul (ic b))
    exact ⟨x, ⟨hx, fun z => (b z).trans (e z)⟩, ix⟩
  · intro g hg i j e v hv
    rw [← e]
    exact ⟨s.acts hg (fixed_delta _ _) hv.1, hv.2.act g⟩
  · intro g hg i fix v hv
    exact D.aut.mem_Fixed.mp hv.1.1 g (s.stabilizer hg fix)

theorem lift {c : Bool → ℂ} (ic : ∀ b, Integral p (c b)) :
    ∃ F : Module.End ℂ D.aut, Respects q H F ∧
      ∀ x ∈ D.aut.Fixed J, Whole p x → Preimage h k J c x (F x) ∧ Whole p (F x) := by
  have := fin_pts D s.raise.co
  cases nonempty_fintype (Points D J)
  obtain ⟨f, good, equiv⟩ := s.choice ic
  let F : Module.End ℂ D.aut := ∑ i, (coord i).smulRight (f i)
  have eval x : F x = ∑ i, coord i x • f i := LinearMap.sum_apply ..
  have basis i : F (delta s.raise.co i) = f i := by
    rw [eval, Finset.sum_eq_single i]
    · rw [coord_delta, unit, ite_eq_left rfl, one_smul]
    · intro j _ ne
      rw [coord_delta, unit, ite_eq_right ne, zero_smul]
    · simp
  refine ⟨F.comp (D.aut.avg J), ?_, ?_⟩
  · intro g hg x
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
        ← D.adm.smooth.normalizer_avg s.raise.co.isCompact (s.normal hg)]
    rw [← expand s.raise.co (D.aut.avg_mem J x)]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨y, rfl⟩ := Orb.mk_surjective i
    have m := move s.raise.co (fun _ => s.vertex hg) y
    rw [m, basis, basis, equiv g hg m]
  · intro x hx ix
    rw [LinearMap.comp_apply, D.adm.smooth.avg_of_mem s.raise.co.isCompact hx]
    refine ⟨⟨?_, fun b => ?_⟩, ?_⟩
    · rw [eval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (good i).1.1
    · rw [← expand s.raise.co hx, map_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, basis, map_smul, map_smul, (good i).1.2, smul_comm]
    · rw [eval]
      exact Whole.sum fun i _ => (good i).2.smul (ix _)

end Stage

end Raising
end OAI.NumberTheory.Transcendence.Modularity

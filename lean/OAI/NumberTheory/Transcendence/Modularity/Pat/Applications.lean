module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Counts
public import OAI.NumberTheory.Transcendence.Modularity.Pat.TraceDesc

/-!
# Consequences at auxiliary level

* HasTrace on testers of auxiliary packets.
* Augmentation multiplicity formula when gaps present.
* Firing equivalence between base and auxiliary panels under residual gap
  condition at auxiliary primes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

variable {p : Primes}

open Arith Arith.Local

namespace Panel

open Pat

variable {Q : Finset Primes} {P : Panel} {ρ : Res p}

theorem Good.trace [PanelTraces] [Packets] [GLq.Theory] [Weighted]
    (hP : P.Good p) (hρ : ρ.Good) :
    ∀ᶠ F in largeCoeff p, ∃ L : ℕ → ℕ,
      ∀ {Q}, P.Fresh p Q →
      ∀ {u : ℕ} {J : Type} [Finite J] (a b : Diamonds p u J Q)
        (w : Finset (ℕ × ℕ))
        (r : P.twSystems Q a b ρ w → GR GQ (OBar p)),
        (∀ i : P.twSystems Q a b ρ w, i.1.Attached ρ (r i)) →
        HasTrace F L Q r (fun χ i => (P.tw Q a b χ).mult p i.1) := by
  filter_upwards [PanelTraces.traces hρ hP] with F h
  obtain ⟨L, h⟩ := h
  refine ⟨L, fun {Q} hf {u} {J} _ a b w r hr => (h hf a b w).descend
    (fun _ he => he.exists_attached hρ) ?_ ?_ r hr⟩
  · rintro e ⟨χ, hw, he, -⟩; exact ⟨hw,he⟩
  · exact fun χ e he hw hm =>
      ⟨χ, hw, he, (hP.tame.tw a b χ).mult_pos.mp hm⟩

variable {u : ℕ} {J : Type}

theorem character_pow (χ : DChar p u J) {q : Primes} (c : (ZMod q)ˣ →* Delta p u J) (x) :
    character χ c x ^ (p.val ^ u) = 1 := by
  change (ιp p (χ (c x))) ^ _ = _
  rw [← map_pow, ← map_pow, Delta.pow_pow_eq_one, map_one, map_one]

variable (a b : Diamonds p u J Q)

theorem agree_tw (χ χ') :
    (P.tw Q a b χ).Agree p (P.tw Q a b χ') := by
  intro q
  by_cases h : q ∈ Q
  · rw [tw_mem _ _ _ _ h, tw_mem _ _ _ _ h]
    apply Probe.Agree.char
    intro g
    have hc (ψ) : Red p (GLq.dia q (character ψ (a q h)) (character ψ (b q h)) g) 1 :=
      Red.of_prime_pow (n := u) (by rw [GLq.dia_apply, mul_pow, character_pow, character_pow, one_mul])
    exact (hc χ).close (hc χ')
  · rw [tw_out _ _ _ _ h, tw_out _ _ _ _ h]
    exact .refl _

variable [Packets]

theorem Tame.twSystems_finite [Finite J] [MixedTate.Modular.Weight.Theory] (h : P.Tame p)
    (ρ : Res p) (w) :
    (P.twSystems Q a b ρ w).Finite := by
  have : Finite (DChar p u J) := Lambda.finite_character _ _
  exact (Set.finite_iUnion (fun χ => (h.tw a b χ).systems_finite ρ w)).subset
    fun _ he => Set.mem_iUnion.mpr he

variable {e : Entry} {w : Finset (ℕ × ℕ)}

theorem Hits.good (h : P.Hits p e) {q} (hs : P q = .sph) : e.Good q :=
  (Probe.sph_hits _).mp (hs ▸ h q)

private theorem at_tw_one (hf : P.Fresh p Q) {q} (h : (P q).Hits p e) :
    (P.tw Q a b 1 q).Hits p e := by
  by_cases hq : q ∈ Q
  · rw [tw_one_mem _ _ _ hq]
    exact Probe.iw_hits_of_good ((Probe.sph_hits _).mp ((hf q hq).2 ▸ h))
  · rwa [tw_out _ _ _ _ hq]

theorem Hits.tw_one (h : P.Hits p e) (hf : P.Fresh p Q) : (P.tw Q a b 1).Hits p e :=
  fun q => at_tw_one a b hf (h q)

theorem Tests.tw_one (h : P.Tests p e) (hf : P.Fresh p Q) : (P.tw Q a b 1).Tests p e :=
  fun q hne => at_tw_one a b hf (h q hne)

theorem mem_twSystems_of_mem (hf : P.Fresh p Q) (he : e ∈ P.systems ρ w) :
    e ∈ P.twSystems Q a b ρ w :=
  ⟨1, he.1, he.2.1, he.2.2.tw_one a b hf⟩

omit [Packets] in
private theorem finprod_scaled (Q : Finset Primes) (f : Primes → ℕ)
    (h : Function.HasFiniteMulSupport f) :
    (∏ᶠ q, (if q ∈ Q then 2 else 1) * f q) = 2 ^ Q.card * ∏ᶠ q, f q := by
  have hs : Function.mulSupport (fun q => if q ∈ Q then 2 else 1) ⊆ (Q : Set Primes) :=
    fun q h => by simpa using h
  rw [finprod_mul_distrib (Q.finite_toSet.subset hs) h,
    finprod_eq_prod_of_mulSupport_subset _ hs]
  simp

variable [GLq.Theory]

theorem Hits.mult_tw_one (hh : P.Hits p e) (h : P.Tame p) (hf : P.Fresh p Q) :
    (P.tw Q a b 1).mult p e = 2 ^ Q.card * P.mult p e := by
  rw [mult, mult, ← finprod_scaled Q _ (h.mult_finite e)]
  apply finprod_congr
  intro q
  split
  · rename_i hq
    have hs := (hf q hq).2
    have hg := hh.good hs
    rw [tw_one_mem _ _ _ hq, hs, Probe.iw_mult hg, Probe.sph_mult hg, mul_one]
  · rename_i hq
    rw [tw_out _ _ _ _ hq, one_mul]

variable [Weighted] {r : GR GQ (OBar p)}

private theorem at_of_tw_one (hf : P.Fresh p Q) (hρ : ρ.Good)
    (hr : e.Attached ρ r) (hg : ∀ q ∈ Q, r.gap q ≠ 0) {q}
    (hq : (P.tw Q a b 1 q).Hits p e) :
    (P q).Hits p e := by
  by_cases hm : q ∈ Q
  · rw [tw_one_mem _ _ _ hm] at hq
    rw [(hf q hm).2, Probe.sph_hits]
    exact of_not_not fun hb => hg q hm (hr.gap_zero hρ (hf.ne hm) hq hb)
  · rwa [tw_out _ _ _ _ hm] at hq

theorem Tame.mult_tw_one (h : P.Tame p) (hf : P.Fresh p Q) (hρ : ρ.Good)
    (hr : e.Attached ρ r) (hg : ∀ q ∈ Q, r.gap q ≠ 0) :
    (P.tw Q a b 1).mult p e = 2 ^ Q.card * P.mult p e := by
  by_cases hh : P.Hits p e
  · exact hh.mult_tw_one a b h hf
  · have hh' : ¬(P.tw Q a b 1).Hits p e :=
      fun h' => hh (fun q => at_of_tw_one a b hf hρ hr hg (h' q))
    rw [← h.mult_pos] at hh
    rw [← (h.tw a b 1).mult_pos] at hh'
    rw [Nat.eq_zero_of_not_pos hh, Nat.eq_zero_of_not_pos hh', mul_zero]

theorem Tame.fires_tw_iff [Counts] (h : P.Tame p) (hf : P.Fresh p Q) (hρ : ρ.Good)
    (hg : ∀ q ∈ Q, ρ.gap q ≠ 0) (χ) :
    (P.tw Q a b χ).Fires ρ ↔ P.Fires ρ := by
  rw [fires_iff_of_agree hρ (h.tw a b χ) (h.tw a b 1)
    (fun q _ => agree_tw a b χ 1 q)]
  constructor
  · rintro ⟨f, he, ht⟩
    obtain ⟨r,hr⟩ := he.exists_attached hρ
    have hg' q (hq : q ∈ Q) : r.gap q ≠ 0 := by
      have hm := tester.residue_gap (r := fun _ => r) (fun _ => hr.reduce) () q
      exact fun e => hg q hq ((map_eq_zero _).mp (hm.symm.trans (by rw [e, map_zero])))
    exact ⟨f, he, fun q hne => at_of_tw_one a b hf hρ hr hg' (ht q hne)⟩
  · rintro ⟨f,he,ht⟩; exact ⟨f, he, ht.tw_one a b hf⟩

end Panel
end OAI.NumberTheory.Transcendence.Modularity

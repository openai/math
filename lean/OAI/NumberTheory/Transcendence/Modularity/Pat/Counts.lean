module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Probes
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Output

/-!
# Consequences of counts

* Panel multiplicity and level bounds.
* Occurrence, firing, agreement.
* Packet count lower bounds.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

theorem Entry.finite_level_dvd [MixedTate.Modular.Weight.Theory] (w : Finset (ℕ × ℕ))
    {N : ℕ} (h : 0 < N) :
    {e : Entry | (e.m, e.i) ∈ w ∧ e.f.level ∣ N}.Finite := by
  refine (w.finite_toSet.biUnion (fun u _ =>
    N.divisors.finite_toSet.biUnion fun n _ =>
      (MixedTate.Modular.Weight.Theory.finite u.1 n).image (Entry.mk u.1 u.2))).subset ?_
  rintro ⟨m,i,f⟩ ⟨hw,hd⟩
  exact Set.mem_biUnion (x := (m,i)) hw
    (Set.mem_biUnion (Nat.mem_divisors.mpr ⟨hd, h.ne'⟩) ⟨f,rfl,rfl⟩)

variable {p : Primes}

namespace Panel

open Pat
variable {ρ : Res p} {P P' : Panel} {e : Entry}

theorem Agree.refl (P : Panel) : P.Agree p P :=
  fun _ => .refl _

theorem Agree.set_self (ha : ∀ q, q ≠ p → Probe.Agree p (P q) (P' q)) (b : Probe p) :
    (P.set p b).Agree p (P'.set p b) := by
  intro q
  obtain rfl | h := eq_or_ne q p
  · simpa using Probe.Agree.refl (p := q) b
  · rw [set_ne _ h, set_ne _ h]
    exact ha q h

theorem Hits.mult_pos (h : P.Hits p e) : 0 < P.mult p e :=
  Nat.pos_of_ne_zero (finprod_ne_zero fun q => ne_of_gt (h q))

variable [Packets]

theorem Tests.eventually_hits (h : P.Tests p e) :
    ∀ᶠ m in atTop, (P.set p (.prin m)).Hits p e :=
  (Probe.eventually_prin_hits p p e).mono fun _ => h.set_hits

theorem fires_iff_eventually_occurs :
    P.Fires ρ ↔ ∀ᶠ m in atTop, (P.set p (.prin m)).Occurs ρ := by
  constructor
  · rintro ⟨f, hr, h⟩
    exact h.eventually_hits.mono fun _ hh => ⟨f, hr, hh⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists
    simpa using hm.fires

theorem Fires.exists_occurs (h : P.Fires ρ) :
    ∃ m : ℕ, 2 ≤ m ∧ (P.set p (.prin m)).Occurs ρ :=
  ((eventually_ge_atTop 2).and (fires_iff_eventually_occurs.mp h)).exists

theorem level_bound_of_ae (ha : ∀ᶠ q in cofinite, P q = .sph) (p : Primes) :
    ∃ N : ℕ, 0 < N ∧ ∀ e, P.Hits p e → e.f.level ∣ N := by
  choose b hb using fun q => (P q).exists_prin p
  obtain ⟨N, hN, h⟩ := Packets.bound (eventually_cofinite.mp ha).toFinset b
  refine ⟨N, hN, fun e he => h e (fun q _ => (Probe.prin_hits ..).mp (hb q e (he q))) ?_⟩
  intro q hq
  simp at hq
  exact (Probe.sph_hits _).mp (hq ▸ he q)

theorem Tame.level_bound (h : P.Tame p) :
    ∃ N : ℕ, 0 < N ∧ ∀ e, P.Hits p e → e.f.level ∣ N :=
  level_bound_of_ae h.ae p

theorem Tame.systems_finite [MixedTate.Modular.Weight.Theory] (h : P.Tame p)
    (ρ : Res p) (w) :
    (P.systems ρ w).Finite := by
  obtain ⟨_, hN, h⟩ := h.level_bound
  exact (Entry.finite_level_dvd w hN).subset fun e he => ⟨he.1, h e he.2.2⟩

variable [GLq.Theory]

theorem mult_finite_of_ae (ha : ∀ᶠ q in cofinite, P q = .sph) (p : Primes) (e : Entry) :
    Function.HasFiniteMulSupport (fun q => (P q).mult p (e.loc q)) := by
  change ∀ᶠ q in cofinite, (P q).mult p (e.loc q) = 1
  filter_upwards [ha, e.f.good_cofinite] with q hq hg
  rw [hq]; exact Probe.sph_mult hg

theorem Tame.mult_finite (h : P.Tame p) (e : Entry) :
    Function.HasFiniteMulSupport (fun q => (P q).mult p (e.loc q)) :=
  mult_finite_of_ae h.ae p e

theorem Tame.mult_pos (h : P.Tame p) :
    0 < P.mult p e ↔ P.Hits p e :=
  ⟨fun hm q => Nat.pos_of_ne_zero fun hc => hm.ne' (finprod_eq_zero _ q hc (h.mult_finite e)),
    Hits.mult_pos⟩

theorem Tame.local_bound (h : P.Tame p) :
    ∃ b : Primes → ℕ, (∀ᶠ q in cofinite, b q = 1) ∧
      (∀ q, P q = .sph → b q = 1) ∧
      ∀ q (e : Entry), (P q).mult p (e.loc q) ≤ b q := by
  choose b hb using fun q => (P q).mult_bound p
  classical
  refine ⟨fun q => if P q = .sph then 1 else b q, h.ae.mono (fun _ he => ite_eq_left he),
    fun _ he => ite_eq_left he, fun q e => ?_⟩
  beta_reduce
  split
  · rename_i he; rw [he]; exact Probe.sph_mult_le e
  · exact hb q e

theorem Tame.mult_bound (h : P.Tame p) :
    ∃ M, ∀ e, P.mult p e ≤ M := by
  obtain ⟨b,hf,_,hb⟩ := h.local_bound
  exact ⟨_, fun e => finprod_le_finprod₀ (h.mult_finite e)
    (fun _ => Nat.zero_le _) (show Function.HasFiniteMulSupport b from hf)
    (fun q => hb q e)⟩

variable [Counts]

theorem occurs_iff_of_agree (hρ : ρ.Good) (hP : P.Good p) (hP' : P'.Good p)
    (ha : P.Agree p P') :
    P.Occurs ρ ↔ P'.Occurs ρ := by
  simpa only [Occurs, hP.tame.mult_pos, hP'.tame.mult_pos] using
    (Counts.paired hρ hP hP' ha).exists_iff 0 0

theorem fires_iff_of_agree (hρ : ρ.Good) (hP : P.Tame p) (hP' : P'.Tame p)
    (ha : ∀ q, q ≠ p → Probe.Agree p (P q) (P' q)) :
    P.Fires ρ ↔ P'.Fires ρ := by
  rw [fires_iff_eventually_occurs, fires_iff_eventually_occurs]
  apply eventually_congr
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact occurs_iff_of_agree hρ
    (hP.set_tidy (Probe.prin_tidy hm)) (hP'.set_tidy (Probe.prin_tidy hm)) (.set_self ha _)

theorem occurs_iff_exists_hits (hρ : ρ.Good) (hP : P.Good p) (m i : ℕ) :
    P.Occurs ρ ↔
      ∃ f : NF m, Entry.Residual ⟨m,i,f⟩ ρ ∧ P.Hits p ⟨m,i,f⟩ := by
  simpa only [Occurs, hP.tame.mult_pos] using
    ((Counts.paired hρ hP hP (.refl _)).exists_iff m i).symm

theorem Hits.occurs (hh : P.Hits p e) (hρ : ρ.Good) (hP : P.Good p) (he : e.Residual ρ) :
    P.Occurs ρ :=
  (occurs_iff_exists_hits hρ hP e.m e.i).mpr ⟨e.f, he, hh⟩

theorem Tests.fires (hh : P.Tests p e) (hρ : ρ.Good) (hP : P.Tame p) (he : e.Residual ρ) :
    P.Fires ρ := by
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop 2).and hh.eventually_hits).exists
  simpa using (h.occurs hρ (hP.set_tidy (Probe.prin_tidy hm)) he).fires

theorem Occurs.card_lower (h : P.Occurs ρ) (hρ : ρ.Good) (hP : P.Good p) :
    ∃ M, ∀ w : Finset (ℕ × ℕ),
      ∑ u ∈ w, (u.1 + 1) ≤ (P.systems ρ w).ncard * M := by
  obtain ⟨M, hM⟩ := hP.tame.mult_bound
  refine ⟨M, fun w => ?_⟩
  have hp := Counts.paired hρ hP hP (.refl _)
  let t (u : ℕ × ℕ) := Set.Finite.toFinset (hp.left u.1 u.2)
  let pack (e : Entry) : (u : ℕ × ℕ) × NF u.1 := ⟨(e.m, e.i), e.f⟩
  have hinj : Function.Injective pack :=
    Function.LeftInverse.injective (g := fun uf => Entry.mk uf.1.1 uf.1.2 uf.2) (fun _ => rfl)
  have he (e : Entry) : pack e ∈ w.sigma t ↔ e ∈ P.systems ρ w := by
    rw [Finset.mem_sigma, mem_systems]
    change ((e.m, e.i) ∈ w ∧ e.f ∈ t (e.m, e.i)) ↔ _
    rw [and_congr_right_iff]
    intro _
    change e.f ∈ (hp.left e.m e.i).toFinset ↔ _
    erw [Set.Finite.mem_toFinset, Function.mem_support, ← hP.tame.mult_pos]
    cases e
    simp only [mass, Nat.pos_iff_ne_zero]
    split <;> simp_all
  have him : pack '' (P.systems ρ w) = ↑(w.sigma t) := by
    ext ⟨⟨m,i⟩,f⟩
    change pack ⟨m,i,f⟩ ∈ pack '' (P.systems ρ w) ↔ pack ⟨m,i,f⟩ ∈ w.sigma t
    rw [he]
    simp [hinj.eq_iff]
  rw [← Set.InjOn.ncard_image hinj.injOn, him, Set.ncard_coe_finset, Finset.card_sigma,
    Finset.sum_mul]
  have hpos := (Paired.pos_iff (hp.left 0 0)).mpr
    (by simpa only [Occurs, hP.tame.mult_pos] using h)
  apply Finset.sum_le_sum
  intro u _
  refine le_trans (Nat.le_mul_of_pos_right _ hpos) ?_
  rw [← hp.eqn u.1 u.2, finsum_eq_sum _ (hp.left _ _)]
  exact Finset.sum_le_card_nsmul _ _ M (fun f _ => by
    unfold mass
    split
    · exact hM _
    · exact Nat.zero_le _)

theorem Occurs.cubic_lower (h : P.Occurs ρ) (hρ : ρ.Good) (hP : P.Good p) :
    ∃ C : ℕ, ∀ D : ℕ,
      D ^ 3 ≤ (P.systems ρ (Finset.range (D+1) ×ˢ Finset.range (D+1))).ncard * C := by
  obtain ⟨M, hM⟩ := h.card_lower hρ hP
  refine ⟨M*2, fun D => ?_⟩
  rw [← mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_right 2 (hM _))
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_assoc, Finset.sum_add_distrib, add_mul _ _ 2, Finset.sum_range_id_mul_two,
    Nat.add_sub_cancel, pow_succ', sq]
  exact Nat.mul_le_mul (by omega) (le_trans (Nat.mul_le_mul_right D (Nat.le_succ _))
    (Nat.le_add_right ..))

end Panel
end OAI.NumberTheory.Transcendence.Modularity

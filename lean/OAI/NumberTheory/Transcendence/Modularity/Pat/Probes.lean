module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Panel
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Global
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Weighted
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Sign
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic

/-!
# Local consequences

* Probe hit predicates and multiplicities.
* Primitive central signs.
* Gap-vs-spherical dichotomy at Iwahori.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local GLq

variable {p q : Primes}

namespace Probe

variable [Packets]

theorem triv_hits {H : Subgroup (GLq q)} (h : H.IsCO) (e : Entry) :
    (basic (.triv ℂ h)).Hits p e ↔ (e.loc q).Fixed H ≠ ⊥ := by
  have := (e.generic q).adm.finite _ h.isOpen
  rw [basic_hits, Test.mult_triv, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]

theorem sph_hits (e : Entry) :
    (sph (q := q)).Hits p e ↔ e.Good q :=
  (triv_hits ..).trans (e.good_iff q).symm

theorem iw_hits (e : Entry) :
    (iw (q := q)).Hits p e ↔ (e.loc q).Fixed (I q) ≠ ⊥ :=
  triv_hits ..

theorem prin_hits (e : Entry) (m : ℕ) :
    (prin (q := q) m).Hits p e ↔ (e.loc q).Fixed (Kp q m) ≠ ⊥ :=
  triv_hits ..

theorem iw_hits_of_good {e : Entry} (h : e.Good q) :
    (iw (q := q)).Hits p e := by
  rw [iw_hits]
  exact ne_bot_of_le_ne_bot ((e.good_iff q).mp h) ((e.loc q).Fixed_anti (K0_le q 1))

theorem Hits.prin_mono {e : Entry} {m n : ℕ} (h : (prin (q := q) m).Hits p e) (hl : m ≤ n) :
    (prin (q := q) n).Hits p e := by
  rw [prin_hits] at *
  exact ne_bot_of_le_ne_bot h ((e.loc q).Fixed_anti (Kp_anti q hl))

theorem eventually_prin_hits (p q : Primes) (e : Entry) :
    ∀ᶠ m in atTop, (prin (q := q) m).Hits p e := by
  filter_upwards [eventually_ge_atTop (e.f.level.factorization q)] with m hm
  rw [prin_hits]
  exact ne_bot_of_le_ne_bot ((e.kOne_iff q m).mpr hm) ((e.loc q).Fixed_anti (Kp_le_K1 q m))

theorem Hits.st_iw {e : Entry} {s : ℤ} (h : (st (q := q) s).Hits p e) :
    (iw (q := q)).Hits p e := by
  obtain ⟨-, z, -, v, hv, hn, -⟩ := (st_hits ..).mp h
  rw [iw_hits]
  exact fun e => hn (Submodule.mem_bot ℂ |>.mp (e ▸ hv))

theorem exists_prin (b : Probe q) (p : Primes) :
    ∃ m, ∀ e, b.Hits p e → (prin (q := q) m).Hits p e := by
  cases b with
  | basic t =>
    obtain ⟨m, -, hm⟩ := (Kp_basis q).mem_iff.mp (t.ker_open.mem_nhds (t.ker.one_mem))
    refine ⟨m, fun e he => ?_⟩
    obtain ⟨a,v,hne⟩ := (t.mult_pos_iff (e.generic q).adm).mp he
    have hf := (e.loc q).Fixed_anti (show Kp q m ≤ t.ker from hm) (t.hom_mem_fixed a v)
    rw [prin_hits]
    exact fun h => hne ((Submodule.mem_bot ℂ).mp (h ▸ hf))
  | st s =>
    refine ⟨1, fun e he => ?_⟩
    rw [prin_hits]
    exact ne_bot_of_le_ne_bot ((iw_hits _).mp he.st_iw)
      ((e.loc q).Fixed_anti (Kp_le_K0 q 1))

variable [Theory]

theorem dia_hits (χ ψ : XT q) (e : Entry) :
    (dia χ ψ).Hits p e ↔ HasIner (e.loc q) (tame q χ) (tame q ψ) :=
  Types.dia_iff (e.generic q) _ ..

theorem iw_hits_iff (e : Entry) :
    (iw (q := q)).Hits p e ↔
      e.Good q ∨ ∃ χ, IsSt (e.loc q) χ ∧ iner q χ = 1 := by
  rw [iw_hits, Spherical.i_iff (e.generic q), ← e.good_iff]

theorem st_hits_iff (s : ℤ) (e : Entry) :
    (st (q := q) s).Hits p e ↔
      ∃ χ, IsSt (e.loc q) χ ∧ iner q χ = 1 ∧ Close p (χ (πq q)) s := by
  constructor
  · intro h
    obtain ⟨hb,z,hz,v,hv,hn,hw⟩ := (st_hits ..).mp h
    obtain ⟨χ, hs, hi⟩ := ((Spherical.i_iff (e.generic q)).mp ((iw_hits _).mp h.st_iw)).resolve_left
      (not_not.mpr hb)
    rw [Spherical.W_st (e.generic q) hs hi hv] at hw
    obtain rfl := neg_inj.mp (smul_left_injective ℂ hn hw)
    exact ⟨χ, hs, hi, hz⟩
  · rintro ⟨χ, hs, hi, hz⟩
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((Spherical.i_iff (e.generic q)).mpr (.inr ⟨χ,hs,hi⟩))
    refine (st_hits ..).mpr ⟨?_, _, hz, v, hv, hn, Spherical.W_st (e.generic q) hs hi hv⟩
    by_contra hg
    obtain ⟨α, β, hp, -⟩ := (Spherical.k_iff (e.generic q)).mp hg
    exact Classify.ps_not_st (e.generic q) hp χ hs

theorem sph_mult {e : Entry} (h : e.Good q) :
    sph.mult p (e.loc q) = 1 := by
  rw [sph, basic_mult, Test.mult_triv]
  exact Spherical.k_dim (e.generic q) ((e.good_iff q).mp h)

theorem sph_mult_le (e : Entry) :
    sph.mult p (e.loc q) ≤ 1 := by
  rcases (sph.mult p (e.loc q)).eq_zero_or_pos with h | h
  · simp [h]
  · exact (sph_mult ((sph_hits _).mp h)).le

theorem iw_mult {e : Entry} (h : e.Good q) :
    iw.mult p (e.loc q) = 2 := by
  rw [iw, basic_mult, Test.mult_triv]
  exact Spherical.i_dim_spherical (e.generic q) ((e.good_iff q).mp h)

theorem dia_mult_le (χ ψ : XT q) (e : Entry) :
    (dia χ ψ).mult p (e.loc q) ≤ 2 :=
  Types.dia_le_two (e.generic q) _ ..

theorem mult_bound (b : Probe q) (p : Primes) :
    ∃ M, ∀ e : Entry, b.mult p (e.loc q) ≤ M := by
  cases b with
  | basic t =>
    obtain ⟨M,h⟩ := Levels.mult_bounded t
    exact ⟨M,fun e => h _ (e.generic q)⟩
  | st s =>
    exact ⟨1,fun e => by rw [mult]; split <;> simp⟩

end Probe

variable {ρ : Res p} {r : GR GQ (OBar p)} {e : Entry}

theorem GR.gap_eq_zero_iff {R : Type} [CommRing R] (r : GR GQ R) (q : Primes) :
    r.gap q = 0 ↔
      (q : R) * (r.tr (FrobQ q))^2 = (q + 1 : R)^2 * (r.det (FrobQ q)).val := by
  rw [gap, sub_eq_zero]
  constructor
  · intro h
    rw [← h, mul_assoc, Units.inv_mul, mul_one]
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

private theorem gap_test (r : GR GQ (OBar p)) (q : Primes) :
    r.gap q = 0 ↔
      (q : ℂ) * (oToC p (r.tr (FrobQ q)))^2 =
      (q + 1 : ℂ)^2 * oToC p (r.det (FrobQ q)).val := by
  rw [GR.gap_eq_zero_iff, ← (oToC_injective p).eq_iff]
  simp

namespace Entry.Attached

theorem gap_ne_zero [Packets] [Theory] (hr : e.Attached ρ r) (hne : q ≠ p)
    (hg : e.Good q) : r.gap q ≠ 0 := by
  obtain ⟨α,β,h,h'⟩ := (Spherical.k_iff (e.generic q)).mp ((e.good_iff q).mp hg)
  obtain ⟨ht,hs⟩ := e.satake hg (.inl h)
  rw [Ne, gap_test, oToC_apply, hr.trace_frob hne hg, oToC_apply, hr.det_frob hne hg,
    ht, hs, mul_left_comm ((q + 1 : ℂ)^2) (q : ℂ)]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  exact mt (mul_left_cancel₀ hq) (Spherical.gap (e.generic q) h h')

variable [Weighted]

omit [Weighted] in
private theorem artπ (q : Primes) : IsArt q (πq q) (Frob q) := by
  rw [show πq q = primeElt q from Units.ext (by simp)]
  exact isArt_art _

theorem det_cent (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p)
    {χ} (hc : IsCentral (e.loc q) χ) :
    oToC p (r.det (FrobQ q)).val = χ (πq q) * q := by
  have h := (hr.compat hρ hne).det hc (artπ q)
  rw [GR.det_map, ν_πq, div_inv_eq_mul] at h
  exact h

theorem cent_close (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p)
    {χ} (hc : IsCentral (e.loc q) χ) :
    Close p (χ (πq q)) 1 := by
  have hq : (q : ZMod p) ≠ 0 := hρ.det_frob hne ▸ Units.ne_zero _
  have h : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  have hd := (hr.red_det hρ hne).div (Red.natCast p q) hq
  rw [div_self hq, hr.det_cent hρ hne hc, mul_div_cancel_right₀ _ h] at hd
  exact hd.close (Red.one p)

theorem gap_eq_zero_of_st (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p)
    {χ} (hs : IsSt (e.loc q) χ) :
    r.gap q = 0 := by
  have hu : HasParam (e.loc q) χ (χ / ν q) := .inr ⟨hs,rfl⟩
  have hd := (hr.compat hρ hne).det_param hu (artπ q)
  have ht := (hr.compat hρ hne).trace hu (artπ q)
  rw [GR.det_map] at hd
  rw [GR.tr_map] at ht
  change oToC p (r.det (FrobQ q)).val = _ at hd
  change oToC p (r.tr (FrobQ q)) = _ at ht
  have h : (χ / ν q) (πq q) = χ (πq q) * q := by simp
  rw [gap_test, hd, ht, h]
  ring

theorem gap_zero [Packets] [Theory] (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p)
    (hi : (Probe.iw (q := q)).Hits p e) (hb : ¬ e.Good q) :
    r.gap q = 0 :=
  let ⟨_, hs, _⟩ := ((Probe.iw_hits_iff _).mp hi).resolve_left hb
  hr.gap_eq_zero_of_st hρ hne hs

end Entry.Attached

namespace Pat

variable [Packets] [Theory] [Weighted]

theorem S_entry_close (hρ : ρ.Good) (hne : q ≠ p) (he : e.Residual ρ) :
    ∃ z : ℂ, Close p z 1 ∧ ∀ v, S (e.loc q) v = z • v := by
  obtain ⟨r,hr⟩ := he.exists_attached hρ
  obtain ⟨χ,hc⟩ := (Classify.central_exists (e.generic q)).exists
  exact ⟨_, hr.cent_close hρ hne hc, hc (πq q)⟩

theorem pick_spec (hρ : ρ.Good) (hne : q ≠ p) (he : e.Residual ρ) {s : ℤ} (hs : s^2 = 1) :
    Close p (pick p q s e) s ∧ ∀ v, S (e.loc q) v = pick p q s e ^ 2 • v := by
  apply Classical.epsilon_spec (p := fun z => Close p z s ∧ ∀ v, S (e.loc q) v = z^2 • v)
  obtain ⟨z,hz,hS⟩ := S_entry_close hρ hne he
  rw [← show (s : ℂ)^2 = 1 from by exact_mod_cast hs] at hz
  obtain ⟨u,rfl,hu⟩ := hz.exists_sqrt
  exact ⟨u, hu, hS⟩

end Pat

end OAI.NumberTheory.Transcendence.Modularity

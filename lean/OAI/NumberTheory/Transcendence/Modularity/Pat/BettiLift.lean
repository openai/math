module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiInterface
import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiFree
import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiUpper

/-!
# Symbol lifting

We complete the proof with the explicit Hecke polynomial. Use the
ordinary lifting, and apply the polynomial to the lift. For upper
values we can use the calculation of `Upper`, with weight filtration
rotated according to the cusp, iteratively. The polynomial kills the
obstruction, so we can adjust by a boundary to get a symbol.
-/

noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open GLQr GLAd
open DP

variable {p q : Primes} {m i j M N : ℕ} {H : Subgroup GLAd}
variable {R S V W : Type} [CommRing R] [CommRing S]
  [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W]
variable {cs : ℤ_[p] →+* R}

/-- Weight coefficient for each representative and filtration step. -/
def factor (R : Type) [CommRing R] (q : Primes) (m i j : ℕ) (a : Choice q) : R :=
  (q.val : R) ^ i * ((topEntry q a : R) ^ (m - j) * (botEntry q a : R) ^ j)

theorem factor_sum (R : Type) [CommRing R] (q : Primes) (m i j : ℕ) :
    (q.val : R) * obstructionRoot q m i j =
      ∑ a, factor R q m i j a * speed q a := by
  rw [Fintype.sum_option]
  simp [factor, topEntry, botEntry, speed, obstructionRoot]
  ring

def rotate (V : Type) [AddCommGroup V] [Module R V] (m i : ℕ) (cs : ℤ_[p] →+* R) :
    Representation R K (Col m V) :=
  (linear R V m i).comp (pmat p cs)

def fil (V : Type) [AddCommGroup V] [Module R V] (m i : ℕ) (cs : ℤ_[p] →+* R)
    (g : K) (j : ℕ) :=
  (step R V m j).comap (rotate V m i cs g)

theorem fil_start (g : K) : fil V m i cs g 0 = ⊥ := by
  rw [fil, step_bot]
  refine bot_unique (fun v e => ?_)
  change v = 0
  have : rotate V m i cs g v = 0 := e
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (rotate V m i cs g⁻¹) this

theorem fil_finish (g : K) : fil V m i cs g (m + 1) = ⊤ := by
  rw [fil, step_top, Submodule.comap_top]

theorem rotate_wide (τ : Representation R H V) (ht : H ≤ K)
    (g : K) (k : H) (v) :
    rotate V m i cs g (wide p m i cs τ ht k v) =
      rotate V m i cs (g * Subgroup.inclusion ht k * g⁻¹)
        (τ k ∘ rotate V m i cs g v) := by
  rw [wide_apply]
  have e : τ k ∘ rotate V m i cs g v = rotate V m i cs g (τ k ∘ v) :=
    (linear_comm ..).symm
  rw [e]
  change rotate V m i cs g (rotate V m i cs _ _) = _
  rw [←Module.End.mul_apply, ←Module.End.mul_apply, ←map_mul, ←map_mul, inv_mul_cancel_right]

theorem pmat_entry_nat {b : GLQr} {k : K} (h : k.val p = ad b p)
    {l r} {n : ℕ} (he : b.val l r = n) :
    pmat p cs k l r = n := by
  have e : zmat p k l r = n := Subtype.ext (by simp [h, he])
  simp [pmat_apply, e]

theorem pmat_upper {b : GLQr} {k : K} (h : k.val p = ad b p) (hb : b ∈ upper) :
    pmat p cs k 1 0 = 0 := by
  rw [← Nat.cast_zero]
  exact pmat_entry_nat h ((mem_upper.mp hb).trans (Nat.cast_zero).symm)

variable {τ : Representation R H V} {ht : H ≤ K}

theorem fil_loop (g : K) (t : loop H g) (hu : t.val ∈ upper)
    (v : Col m V) (hv : v ∈ fil V m i cs g j) :
    wide p m i cs τ ht (turn H g t) v ∈ fil V m i cs g j := by
  rw [fil, Submodule.mem_comap, rotate_wide]
  exact step_stable _ (pmat_upper (by simp [turn_val, mul_assoc]) hu) (step_test _ hv)

variable {U : Submodule R (Col m V)}
variable (b : LowerBase q N (wide p m i cs τ ht) U)
  (hp : p ≠ q) (hτ : TrivialOn τ (Kp N))
include hp hτ

theorem fil_factor (g : K) (a : Choice q)
    (v : Col m V) (hv : v ∈ fil V m i cs g (j + 1)) :
    wide p m i cs τ ht (b.k g.prop a) v - factor R q m i j a • v ∈ fil V m i cs g j := by
  rw [fil, Submodule.mem_comap, map_sub, map_smul, rotate_wide,
    hτ.eq _ (adjust_mem b.hN b.hq g.prop a)]
  let k := g * Subgroup.inclusion ht (b.k g.prop a) * g⁻¹
  have e : k.val p = ad (globalRep q a) p := by
    simp [k, LowerBase.k, adjust_away hp, mul_assoc]
  have h := pmat_upper (cs := cs) e (global_upper q a)
  have r0 := pmat_entry_nat (cs := cs) e (diagonal q a).1
  have r1 := pmat_entry_nat (cs := cs) e (diagonal q a).2.1
  have det : (pmat p cs k).det = q.val := by
    rw [Matrix.det_fin_two, h, mul_zero, sub_zero, r0, r1]
    cases a <;> simp [topEntry, botEntry]
  have low := step_lower i h (show rotate V m i cs g v ∈ step R V m (j + 1) from hv)
  rw [det, r0, r1] at low
  exact low

omit hp hτ in
theorem UpperValues.subtract {d d' : Ind → V} {ν : Representation R H V}
    {L : Submodule R V} (hd : UpperValues ν L d) (hd' : UpperValues ν L d') (r : R) :
    UpperValues ν L (d - r • d') where
  coc := (cocycles R V).toSubmodule.sub_mem hd.coc (hd'.coc.smul r)
  level := (Pat.level ν).sub_mem hd.level (hd'.level.smul r)
  inside a ha g := L.sub_mem (hd.inside a ha g) (L.smul_mem r (hd'.inside a ha g))

open Polynomial

include b

theorem iterate [GLq.Hecke] (hM : 3 ≤ M) (hn : H ≤ Kp M) {σ : R →+* S}
    (u : Col m V →ₛₗ[σ] W) (ker : U ≤ u.ker)
    (n : ℕ) {d} (hd : UpperValues (wide p m i cs τ ht) U d)
    (loops : ∀ g : K, ∀ t : loop H g, t.val ∈ upper →
      d (t, g) ∈ boundaries (wide p m i cs τ ht) U t ⊔ fil V m i cs g n) :
    ∃ c ∈ Symbols (wide p m i cs τ ht),
      u ∘ c = aeval (opT (raw S W) q)
        (∏ j ∈ Finset.range n, (X - C (obstructionRoot q m i j : S))) (u ∘ d) := by
  induction n generalizing d with
  | zero =>
    simp only [fil_start, sup_bot_eq] at loops

    obtain ⟨z, hz, inside, e⟩ := exists_potential (meets_K upper le_rfl H)
      hd.coc hd.level U b.stable hd.inside (by
        intro g hg
        obtain ⟨t, htu, gen⟩ := loop_generator hM hn hg
        obtain ⟨v, hv, ev⟩ := loops ⟨g, hg⟩ t htu
        exact ⟨v, hv, fun a ha hl => hd.delta_zpowers ev.symm (gen ⟨_, hl⟩ ha)⟩)
    refine ⟨_, symbol_of_potential hd.coc hd.level hz e, ?_⟩
    rw [Finset.range_zero, Finset.prod_empty, map_one, Module.End.one_apply]
    funext x
    have hx : u (diff z x) = 0 := ker (U.sub_mem (inside _) (inside _))
    rw [Function.comp_apply, Pi.sub_apply, map_sub, hx, sub_zero]
    rfl
  | succ n ih =>
    let r := obstructionRoot q m i n
    obtain ⟨c, hc, ec⟩ := ih ((b.apply_T hd).subtract hd r) (by
      intro g t hu
      refine b.lower g.prop (loop_upper hM hn g.prop ⟨t.prop, hu⟩) hu
        _ _ ?_ _ (fil_factor b hp hτ g) _ (factor_sum ..) hd (loops g t hu)
      rw [← map_inv]
      exact fil_loop g t⁻¹ (upper.inv_mem hu))

    refine ⟨c, hc, ?_⟩
    rw [ec, Finset.prod_range_succ, map_mul, Module.End.mul_apply]
    apply congrArg
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      ← comp_opT R S u]
    change _ = _ - (r:S) • (u ∘ d)
    ext x
    simp

omit hp hτ b

public theorem SymbolLifting.assemblyStep [GLq.Hecke] : SymbolLifting where
  lift := by
    intro R S V W _ _ _ _ _ _ H p q m i cs τ ht ν σ M N hM hn hN hτ hp hq u hu hs f hf
    obtain ⟨hf, hl⟩ := mem_symbols.mp hf
    obtain ⟨d, dc, dl, e⟩ := ordinary_lift hM hn u.toAddMonoidHom hu hs hf.toIsCocycle hl
    change u ∘ d = f at e
    subst f
    have hd : UpperValues (wide p m i cs τ ht) u.ker d := {
      coc := dc
      level := dl
      inside := fun _ ha _ => hf.upper _ _ (mem_upper.mp ha) }
    have base : LowerBase q N (wide p m i cs τ ht) u.ker := {
      hN := hN
      hq := hq
      sub := hτ.le
      compact := ht
      sph := (hτ.anti (Subgroup.map_le_iff_le_comap.mpr
        (single_mem_Kp_of_ndvd (ndvd hq)))).wide_single hp m i cs ht
      stable := fun k v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hu, hv, map_zero]
      unit := by
        have : IsUnit (q.val : ℤ_[p]) :=
          PadicInt.isUnit_iff.mpr <| PadicInt.norm_natCast_eq_one_iff.mpr <|
            (Nat.coprime_primes p.prop q.prop).mpr (fun e => hp (Subtype.ext e))
        simpa using this.map cs }
    exact iterate base hp hτ hM hn u le_rfl (m + 1) hd (by simp [fil_finish])

end OAI.NumberTheory.Transcendence.Modularity.Pat

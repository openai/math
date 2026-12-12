module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseSpectrum
public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseNormalize

/-!
# Fading of spot powers

We connect characteristic-zero clean spaces back to primary spaces:
any integral element, reduced modulo p^b or to the residue field,
is primary. This is because powers of observed centered operators tend
to zero (pointwise testing enough, as each level of reduction is
finitely detected).

Also: normalize a clean symbol by scalar so all coordinates are
integral and one is 1. Again use finite detection.

Then: coordinatewise weight transfer modulo p^b.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar


abbrev Coord (m : ℕ) (J : Type) := Ind × Fin (m+1) × J

variable {m i : ℕ} {J R : Type}

def Coord.get [CommRing R] (k : Coord m J) : Sheet m J R →ₗ[R] R where
  toFun x := x k.1 k.2.1 k.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Coord.get_map {S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (k : Coord m J) (x : Sheet m J R) :
    k.get (changeBy f x) = f (k.get x) :=
  rfl

theorem coord_ext [CommRing R] {x y : Sheet m J R}
    (h : ∀ k : Coord m J, k.get x = k.get y) : x = y :=
  funext fun _ => funext fun _ => funext fun _ => h (_,_,_)

variable {p : Primes} {ρ : Res p} {s : Signs}
variable (E : EichlerMap p m i)

section Normalize

variable {t : Test (OBar p) GLAd} {hk : t.H ≤ K}

theorem normalize_sheet {x : Sheet m t.IX ℂ}
    (hx : x ∈ sheets p m i (algebraMap _ ℂ) (t.map (oToC p)) hk)
    (hn : x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y, changeBy (oToC p) y = c • x ∧ ∃ k : Coord m t.IX, k.get y = 1 := by
  obtain ⟨B,hB⟩ := exists_detects t.co.isOpen
  have ne : (fun k : B × Fin (m+1) × t.IX => x k.1.val k.2.1 k.2.2) ≠ 0 := by
    intro e
    refine hn (hB.zero hx (fun a ha => ?_))
    exact funext fun b => funext fun c => congrFun e (⟨a,ha⟩,b,c)
  obtain ⟨c,hc,hi,⟨a,b,d⟩,he⟩ := scale_to_one p ne
  have hs := Submodule.smul_mem _ c hx
  have hd : ∀ v ∈ B, (c • x) v ∈ Set.range (gridMap (oToC p)) := by
    intro v hv
    choose z hz using fun b d => (hi (⟨v,hv⟩,b,d)).exists_oToC
    exact ⟨z,funext fun b => funext fun d => hz b d⟩
  obtain ⟨y,_,ey⟩ := hB.descend (ww p m i (algebraMap _ _) t hk)
    (gridMap (oToC p)) (ww_map _ _ _ _ _ _ _ rfl)
    (gridMap_injective (oToC_injective p)) hs hd
  refine ⟨c,hc,y,ey,(a.val,b,d),oToC_injective p ?_⟩
  rw [map_one]
  exact (congrFun (congrFun (congrFun ey _) _) _).trans he

end Normalize

variable [Packets]

private theorem fade {t : Test ℂ GLAd} (ht : Signed p t s)
    (h : Tuned ρ s) {x} (hx : x ∈ clean E ρ s t) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a : Spot in observe s, ∀ k : Coord m t.IX, ∀ᶠ n : ℕ in atTop,
      pnorm p (k.get (((a.move (V := Strip m t.IX ℂ) ℂ -
        (a.center ρ s : ℂ) • 1)^n) x)) ≤ r := by
  refine clean_induction E (P := fun z => ∀ᶠ a : Spot in observe s,
    ∀ k : Coord m t.IX, ∀ᶠ n : ℕ in atTop,
      pnorm p (k.get (((a.move (V := Strip m t.IX ℂ) ℂ -
        (a.center ρ s : ℂ) • 1)^n) z)) ≤ r) x hx ?_ ?_ ?_
  · simp [hr.le]
  · intro x y ix iy
    filter_upwards [ix, iy] with a ix iy k
    filter_upwards [ix k, iy k] with n hx hy
    rw [map_add, map_add]
    exact (pnorm_na p _ _).trans (max_le hx hy)
  · intro f hf d y hy
    filter_upwards [h.close hf, eventually_usable ht] with a hc ha k
    by_cases he : atom E f d y = 0
    · simp [he, hr.le]
    let z := a.pitch p s (form i f) - a.center ρ s
    have eigen :
        (a.move (V := Strip m t.IX ℂ) ℂ - (a.center ρ s : ℂ) • 1).HasEigenvector z
          (atom E f d y) := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, he⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        move_eq_pitch E ht hy ha]
      exact (sub_smul ..).symm
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one ((pnorm p).nonneg z) hc.lt).mul_const
      (pnorm p (k.get (atom E f d y)))
    filter_upwards [lim.eventually (ge_mem_nhds (show 0 * _ < r from by simpa))] with n hn
    rw [eigen.pow_apply, map_smul, smul_eq_mul, map_mul, map_pow]
    exact hn

variable [CommRing R] {t : Test (OBar p) GLAd} {hk : t.H ≤ K}

private abbrev tick (ρ : Res p) (s : Signs) (a : Spot) (n : ℕ) :
    Module.End R (Sheet m J R) :=
  (a.move R - (a.center ρ s : R) • 1)^n

omit [Packets] in
private theorem tick_map (a : Spot) (n : ℕ)
    (f : OBar p →+* R) (x : Sheet m J (OBar p)) :
    tick ρ s a n (changeBy f x) = changeBy f (tick ρ s a n x) :=
  (a.map_pow _ _ (gridMap f) x _ _).symm

omit [Packets] in
private theorem tick_stable [GLq.Hecke] {t : Test R GLAd}
    (ht : Signed p t s) (a : Spot) (ha : a.Usable p s t)
    {hk : t.H ≤ K} {cs : ℤ_[p] →+* R} {x} (hx : x ∈ sheets p m i cs t hk) (n : ℕ) :
    tick ρ s a n x ∈ sheets p m i cs t hk := by
  unfold tick
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact sub_mem (ha.sheets_move ht ih) (Submodule.smul_mem _ _ ih)

theorem reduce [GLq.Hecke] (ht : Signed p t s) (h : Tuned ρ s)
    {x : Sheet m t.IX (OBar p)}
    (hx : changeBy (oToC p) x ∈ clean E ρ s (t.map (oToC p)))
    {b : ℕ} (hb : (p.val : R)^b = 0) (f : OBar p →+* R) :
    changeBy f x ∈ band ρ s m i (f.comp (algebraMap _ _)) (t.map f) hk := by
  have xs : x ∈ sheets p m i (algebraMap _ _) t hk :=
    (sheets_map_iff (cs' := algebraMap _ ℂ) (oToC p) rfl (oToC_injective p)).mp
      (clean_le E hx)
  have ys := sheets_map f rfl xs
  refine ⟨ys, mem_primary.mpr ?_⟩
  obtain ⟨B,det⟩ := exists_detects t.co.isOpen
  have hp : 0 < (p.val : ℝ)⁻¹ ^ b := by have := p.prop.pos; positivity
  filter_upwards [eventually_usable ht, fade E (ht.map _) h hx hp] with a ha dec
  have small : ∀ᶠ n : ℕ in atTop, ∀ v : B, tick ρ s a n (changeBy f x) v.val = 0 := by
    simp only [funext_iff, eventually_all]
    intro v r c
    let k : Coord m t.IX := (v.val,r,c)
    filter_upwards [dec k] with n hn
    change pnorm p (k.get (tick ρ s a n (changeBy (oToC p) x))) ≤ _ at hn
    rw [tick_map, Coord.get_map, pnorm_oToC] at hn
    obtain ⟨z,hz⟩ : (p.val : OBar p)^b ∣ k.get (tick ρ s a n x) := by
      rwa [dvd_iff_norm_le, norm_pow, norm_p_integers]
    change k.get (tick ρ s a n (changeBy f x)) = 0
    rw [tick_map, Coord.get_map, hz, map_mul, map_pow, map_natCast, hb, zero_mul]
  obtain ⟨n,hn⟩ := small.exists
  exact (Module.End.mem_maxGenEigenspace ..).mpr ⟨n,
    det.zero (tick_stable (ht.map f) a (ha.map f) ys n) (fun v hv => hn ⟨v,hv⟩)⟩

/-! ## Changing weight when the coefficient action simplifies -/

section

omit [Packets]

variable {m' i' : ℕ} {t u : Test R GLAd} {cs : ℤ_[p] →+* R}
variable {hk : t.H ≤ K} {hk' : u.H ≤ K}

theorem band_coeff (g : Strip m t.IX R →ₗ[R] Strip m' u.IX R) (le : u.H ≤ t.H)
    (hg : ∀ k v, g (ww p m i cs t hk (Subgroup.inclusion le k) v) =
      ww p m' i' cs u hk' k (g v))
    {x} (hx : x ∈ band ρ s m i cs t hk) :
    g ∘ x ∈ band ρ s m' i' cs u hk' :=
  ⟨⟨hx.1.1.map g, fun a b k => by
    change g (x (a, b * (Subgroup.inclusion le k).val)) = _
    rw [hx.1.2, ← map_inv, hg]
    rfl⟩, map_primary _ g hx.2⟩

theorem band_finite [IsNoetherianRing R] :
    Module.Finite R (band ρ s m i cs t hk) := by
  have : Module.Finite R (sheets p m i cs t hk) := symbols_finite t.co.isOpen _
  exact Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective _)

end

omit [Packets] in
/-- Rank effect of weight in characteristic p. -/
theorem band_finrank {R : Type} [Field R] {t : Test R GLAd} {hk : t.H ≤ K}
    {cs : ℤ_[p] →+* R} (hp : (p.val : R) = 0)
    (ht : Signed p t s) :
    Module.finrank R (band ρ s m i cs t hk) =
      (m+1) * Module.finrank R (band ρ s 0 0 cs t hk) := by
  have simpW k v : ww p m i cs t hk k v = t.cotest k ∘ v :=
    ww_Kp _ _ _ _ _ _ (n := 2) (by simp [hp]) (ht.tidy k.prop) _
  let row (r : Fin (m+1)) : Strip m t.IX R →ₗ[R] Strip 0 t.IX R :=
    LinearMap.funLeft _ _ (fun _ => r)
  let out (r : Fin (m+1)) : band ρ s m i cs t hk →ₗ[R] band ρ s 0 0 cs t hk :=
    ((row r).compLeft Ind).restrict fun x hx =>
      band_coeff (row r) le_rfl (by intro k v; rw [simpW,ww_zero_zero]; rfl) hx
  have hb : Function.Bijective (LinearMap.pi out) := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext a r
      exact congrFun (congrFun (congrArg Subtype.val (congrFun e r)) a) 0
    intro y
    let put (r : Fin (m+1)) : Strip 0 t.IX R →ₗ[R] Strip m t.IX R :=
      (LinearMap.single _ _ r).comp (LinearMap.proj 0)
    have mem (r) : put r ∘ (y r).val ∈ band ρ s m i cs t hk :=
      band_coeff (put r) le_rfl (by
        intro k v
        rw [simpW,ww_zero_zero]
        funext d
        change Pi.single (M := fun _ => t.IX → R) r (t.cotest k (v 0)) d =
          t.cotest k (Pi.single (M := fun _ => t.IX → R) r (v 0) d)
        by_cases e : d = r <;> simp [e]) (y r).prop
    refine ⟨⟨_, sum_mem (t := Finset.univ) (fun r _ => mem r)⟩, ?_⟩
    funext r
    apply Subtype.ext
    funext a d
    rw [show d = 0 from @Subsingleton.elim (Fin 1) _ _ _]
    change (∑ l, put l ∘ (y l).val) a r = _
    simp [put, Pi.single_apply]
  have : Module.Finite R (band ρ s 0 0 cs t hk) := band_finite
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_pi_fintype]
  simp

variable {H : Subgroup GLAd}

/-- Base change of a trivial test. -/
abbrev baseTest (p : Primes) (ho : H.IsCO) :=
  (Test.triv (OBar p) ho).map (oToC p)

omit [Packets] in
theorem triv_map_ker (ho : H.IsCO) (f : OBar p →+* R) :
    ((Test.triv (OBar p) ho).map f).ker = H := by
  rw [Test.map_triv, Test.triv_ker]

omit [Packets] in
private theorem band_clip
    (ho : H.IsCO) {t : Test R GLAd} (hk : t.H ≤ K) {b} (hz : (p.val : R)^b = 0)
    (hdeep : H ≤ Kp (p.val ^ b)) (le : H ≤ t.ker)
    (f : OBar p →+* R) (r : Fin (m+1)) (c : t.IX)
    {cs : ℤ_[p] →+* R} {x} (hx : x ∈ band ρ s m i cs t hk)
    {hv : H ≤ K} :
    (fun a _ _ => x a r c) ∈ band ρ 0 0 0 cs ((Test.triv _ ho).map f) hv := by
  let g : Strip m t.IX R →ₗ[R] Strip 0 (Fin 1) R :=
    { toFun := fun v _ _ => v r c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine band_coeff (u := (Test.triv _ ho).map f) (t := t) (hk' := hv)
    g (le.trans t.ker_le) ?_ (show x ∈ band ρ 0 m i cs t hk from
    ⟨hx.1, primary_zero hx.2⟩)
  intro k v
  let l := Subgroup.inclusion (le.trans t.ker_le) (k : H)
  rw [ww_Kp _ _ _ _ t hk (g := l) hz (hdeep k.prop), ww_zero_zero,
    t.cotest_ker (g := l) (le k.prop),
    Test.cotest_ker _ (g := k) (by rw [triv_map_ker]; exact k.prop)]
  rfl

/-- Weight transfer on a coordinate of symbols. Suppose H is deep enough,
acting trivially on the high test. Then *each single* coordinate of a high
integral clean symbol is congruent to a coordinate of an integral low clean
one (low: weight two, trivial test, same residual constraint).
-/
theorem transfer [GLq.Hecke] [FrobeniusDensity] [SymbolLifting]
    (low : EichlerMap p 0 0)
    (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    {x : Sheet m t.IX (OBar p)}
    (hx : changeBy (oToC p) x ∈ clean E ρ s (t.map (oToC p)))
    (ho : H.IsCO) (le : H ≤ t.ker)
    {b} (hdeep : H ≤ Kp (p.val ^ b))
    (f : OBar p →+* R) (hs : Function.Surjective f)
    (hz : (p.val : R)^b = 0)
    (r : Fin (m+1)) (c : t.IX) :
    ∃ y : Sheet 0 (Fin 1) (OBar p),
      changeBy (oToC p) y ∈ clean low ρ 0 (baseTest p ho) ∧
      ∀ a, f (x a r c) = f (y a 0 0) := by
  have hu : Signed p (Test.triv (OBar p) ho) 0 :=
    signed_zero ((le.trans t.ker_le).trans ht.tidy)
  have hm := reduce E (hk := Signed_le ht) ht h hx hz f
  obtain ⟨y,-,ey,hy⟩ := liftBar low hu hρ (tuned_zero _) f hs
    (band_clip ho (Signed_le (ht.map f)) hz hdeep (le.trans (t.ker_le_map_ker f)) f
      r c hm (hv := Signed_le hu))
  exact ⟨y,hy,fun a => congrFun (congrFun (congrFun ey.symm a) _) _⟩

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Spacing
public import OAI.NumberTheory.RankCircuits.LT.Amp.WeakIwa

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped Pointwise

lemma through (x : Ade K) (u : (Ade K)ˣ) :
    upper x * diagA u = diagA u * upper (u⁻¹.val * x) := by
  ext <;> simp

local notation "rat" => GL2.map (Ade.diag (K := K))

/-- Tentative representative leaving an upper entry free. -/
private def ladder (s : ℝ) (x : Ade K) (n : ℤ) : G :=
  upper x * diagA (Ade.dial K s ^ n)

private lemma weak (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 0 < s) :
    ∃ C : Set (GL2 (Ade K)), IsCompact C ∧
      ∀ g, ∃ γ n x, ∃ c ∈ C, g = wall K s γ * ladder s x n * c ∧
        ∃ z, ∃ ρ : Kˣ, wall K s γ = scalar z * diagA (Ade.diagU ρ) := by
  let d := Ade.dial K s
  obtain ⟨B, hB, dome⟩ := Ade.dome K hs
  have scale u : ∃ ρ, ∃ n : ℤ, ∃ v ∈ B, u = Ade.diagU ρ * d ^ n * v := by
    obtain ⟨r, j, h⟩ := dome u
    refine ⟨r⁻¹,-j,_,h, ?_⟩
    rw [map_inv, zpow_neg, ← mul_inv, inv_mul_cancel_left]
  obtain ⟨A, hA, spin⟩ := Ade.weak_iwasawa K
  refine ⟨_, ((hB.image continuous_diagA).mul
    (hB.image continuous_scalar)).mul hA.inv, fun g => ?_⟩
  obtain ⟨k,hk,e⟩ := spin g
  obtain ⟨t,u,m,tri⟩ := GL.triangular e
  obtain ⟨ρ,n,v,hv,rfl⟩ := scale u
  obtain ⟨p,j,w,hw,rfl⟩ := scale m
  let z := Ade.diagU p * d ^ j
  let γ : Latch K := (scalar p * diagA ρ, Multiplicative.ofAdd j)
  have wall_eq : wall K s γ = scalar z * diagA (Ade.diagU ρ) := by
    dsimp [γ,z]
    rw [wall_apply]
    dsimp
    rw [map_mul, map_scalar, map_diagA, ← mul_assoc, ← map_mul, mul_comm _ (d ^ j)]
    rfl
  let x := (Ade.diagU ρ)⁻¹.val * t
  refine ⟨γ,n,x,diagA v * scalar w * k⁻¹,
    Set.mul_mem_mul (Set.mul_mem_mul ⟨_,hv,rfl⟩ ⟨_,hw,rfl⟩) (Set.inv_mem_inv.mpr hk),
    ?_, z,ρ,wall_eq⟩
  rw [wall_eq, ladder, ← mul_assoc _ _ k⁻¹, ← mul_assoc _ _ (scalar w),
      eq_mul_inv_iff_mul_eq, tri, mul_assoc _ (upper t), map_mul, mul_assoc,
      (scalar_commute _ w).eq, map_mul diagA, map_mul diagA]
  simp only [← mul_assoc]
  rw [mul_assoc _ (upper t), through, ← mul_assoc]

/-- For a large negative rung many rational rows have bounded output,
thus a nonzero one has tiny output. -/
private lemma tiny_row (hs : 0 < s) {P : Ade K × Ade K → Prop}
    (h : ∀ᶠ v in 𝓝 0, P v) :
    ∀ᶠ j : ℕ in atTop,
      ∀ x, ∃ R : GL2 K,
        P ((rat R * ladder s x (-j)).c, (rat R * ladder s x (-j)).d) := by
  obtain ⟨B,hB,b⟩ := Ade.cocompact K
  obtain ⟨N, col⟩ := collision (Ade.box_compact.prod hB) (fun u v => P (u-v)) (by
    intro x
    have q := (continuous_fst.sub continuous_snd).tendsto (x,x)
    simp only [Pi.sub_apply, sub_self] at q
    exact q.eventually h)
  filter_upwards [rear_family (K := K) hs N] with j hj x
  let a (i : Fin N) := (i.val : K)
  choose r hr using fun i => b (Ade.diag (a i) * x)
  let d := (Ade.dial K s ^ j)⁻¹.val
  obtain ⟨i,k,ne,hit⟩ := col (fun i =>
    (d * Ade.diag (a i), Ade.diag (a i) * x + Ade.diag (r i))) (fun i => ⟨hj i, hr i⟩)
  have ha : a i ≠ a k := fun e => ne (Fin.ext (Nat.cast_injective e))
  let R : GL2 K := ⟨0, -1, a i - a k, r i - r k, by simp [sub_ne_zero.mpr ha]⟩
  refine ⟨R, ?_⟩
  convert hit using 1
  rw [ladder, zpow_neg, zpow_natCast]
  unfold d
  generalize (Ade.dial K s ^ j)⁻¹ = e
  ext1 <;> simp [R] <;> ring

/-- For tiny bottom row and bounded b, this element cannot be a nonzero principal adele. -/
private def guardVal (v : Ade K × Ade K) (b : G × Ade K) : Ade K :=
  (v.1 * b.1.b + v.2 * b.1.d)^2 * b.2 * b.1.det⁻¹.val

private lemma guarded {S : Set (G × Ade K)} (hS : IsCompact S) :
    ∀ᶠ v : Ade K × Ade K in 𝓝 0,
      ∀ b ∈ S, ∀ y : K, Ade.diag y = guardVal v b → y = 0 := by
  apply hS.eventually_forall_of_forall_eventually
  intro b _
  have c : Continuous (fun p : _ × _ => guardVal (K := K) p.1 p.2) := by
    unfold guardVal
    exact Continuous.mul (by fun_prop)
      (Units.continuous_val.comp (continuous_det.comp continuous_snd.fst).inv)
  have h := c.tendsto (0,b)
  rw [show guardVal 0 b = 0 by simp [guardVal]] at h
  exact h.eventually (Ade.isolated K)

/-- Comparing two triangular displays produces the principal adele. -/
private lemma guard_identity {n m : ℤ} {x y : Ade K} {R : GL2 K} {b : G} {ρ : Kˣ} {z}
    (eqn : rat R * ladder s x n * b =
      scalar z * diagA (Ade.diagU ρ) * ladder s y m) :
    Ade.diag (R.det / ρ).val =
      guardVal ((rat R * ladder s x n).c, (rat R * ladder s x n).d)
        (b, (Ade.dial K s ^ (m-n)).val) := by
  have hz : (scalar z * diagA (Ade.diagU ρ) * ladder s y m).d = z.val := by
    rw [ladder]
    generalize Ade.dial K s ^ m = t
    simp
  dsimp only [guardVal]
  rw [← GL2.mul_d, eqn, hz]
  let a := Ade.dial K s
  refine congrArg Units.val (show Ade.diagU (R.det / ρ) = z^2 * a^(m-n) * b.det⁻¹ from ?_)
  have e : Ade.diagU R.det * a^n * b.det = z^2 * Ade.diagU ρ * a^m := by
    have h := congrArg (⇑GL2.det) eqn
    simp only [ladder, map_mul, det_map, det_upper, det_diagA, one_mul, det_scalar] at h
    exact h
  rw [map_div, div_eq_iff_eq_mul, zpow_sub]
  calc
    _ = z^2 * Ade.diagU ρ * a^m * b.det⁻¹ * (a^n)⁻¹ := by rw [← e]; group
    _ = _ := by
      rw [mul_right_comm _ b.det⁻¹, mul_assoc, mul_assoc, mul_assoc,
        mul_comm (Ade.diagU ρ)]
      simp only [mul_assoc]

/-- Sufficiently negative rungs can be improved. -/
private lemma improved (hs : 0 < s) :
    ∃ C : Set G, ∃ L : ℕ, IsCompact C ∧
      ∀ g, ∃ n ≥ -(L : ℤ), ∃ γ x, ∃ c ∈ C,
        g = wall K s γ * ladder s x n * c := by
  obtain ⟨C,hC,weakRep⟩ := weak K hs
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (tiny_row hs (guarded ((hC.mul hC.inv).prod Ade.box_compact)))
  refine ⟨C,L,hC,fun g => ?_⟩
  let P (n : ℤ) := ∃ γ x, ∃ c ∈ C, g = wall K s γ * ladder s x n * c
  change ∃ n ≥ -(L : ℤ), P n
  by_contra! bad
  have bound (n) (h : P n) : n ≤ -(L : ℤ) :=
    (not_le.mp fun e => bad n e h).le
  have existsP : ∃ n, P n := by
    obtain ⟨γ,n,x,c,hc,e,-⟩ := weakRep g
    exact ⟨n,γ,x,c,hc,e⟩
  obtain ⟨n,hn,maximal⟩ := Int.exists_greatest_of_bdd ⟨_,bound⟩ existsP
  have low := bound n hn
  obtain ⟨γ,x,c,hc,e⟩ := hn
  have get := hL (-n).toNat (by omega) x
  rw [show -((-n).toNat : ℤ) = n by omega] at get
  obtain ⟨R,hR⟩ := get
  obtain ⟨δ,m,y,c',hc',e',z,ρ,w⟩ := weakRep (rat R * ladder s x n * c)
  have pm : P m := by
    refine ⟨γ * (R,1)⁻¹ * δ, y, c', hc', ?_⟩
    rw [map_mul, map_mul, map_inv, wall_main, mul_assoc _ (wall K s δ),
      mul_assoc _ _ c', ← e', e]
    group
  have lower := maximal m pm
  have box : (Ade.dial K s ^ (m-n)).val ∈ Ade.box K := by
    rw [show m-n = -((n-m).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
    exact rear_box_one K hs _
  rw [w, ← mul_inv_eq_iff_eq_mul, mul_assoc _ c] at e'
  exact (R.det / ρ).ne_zero (hR _
    ⟨Set.mul_mem_mul hc (Set.inv_mem_inv.mpr hc'), box⟩
    _ (guard_identity e'))

variable (K)

lemma tower (hs : 0 < s) :
    ∃ C : Set G, IsCompact C ∧ ∀ g,
      ∃ γ, ∃ n : ℕ, ∃ c ∈ C, g = wall K s γ * diagA (Ade.dial K s ^ n) * c := by
  obtain ⟨C,L,hC,rep⟩ := improved (K := K) hs
  obtain ⟨B,hB,pick⟩ := Ade.cocompact K
  let d := Ade.dial K s
  let shift := diagA (d ^ (-(L : ℤ)))
  refine ⟨_, (((Ade.box_compact.mul hB).image continuous_upper).mul
    (isCompact_singleton (x := shift))).mul hC, fun g => ?_⟩
  obtain ⟨m,hm,γ,x,c,hc,e⟩ := rep g
  let n := (m+L).toNat
  obtain ⟨a,ha⟩ := pick x
  let y := (d^n)⁻¹.val * (x + Ade.diag a)
  have pass : ladder s x m =
      upper (Ade.diag (-a)) * ((diagA (d^n) * upper y) * shift) := by
    rw [ladder, ← through, ← mul_assoc, ← mul_assoc, ← upper_add, map_neg,
      add_comm x, neg_add_cancel_left, mul_assoc]
    rw [show m = (n : ℤ) + (-(L : ℤ)) by dsimp [n]; omega,
      zpow_add, zpow_natCast, map_mul]
  refine ⟨γ * (upper (-a), 1), n, upper y * shift * c,
    Set.mul_mem_mul (Set.mul_mem_mul
      ⟨_,Set.mul_mem_mul (rear_box_one K hs n) ha,rfl⟩ rfl) hc, ?_⟩
  rw [e, pass, map_mul, wall_main, map_upper]
  simp only [d, mul_assoc]

end OAI.NumberTheory.RankCircuits.LT.Kernel

module
public import OAI.NumberTheory.ShaFiniteness.Jets.Track
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.RankCircuits.EC.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial

variable {E : Geo} {u : Param} {K L : Amb} {p : Nat.Primes} {e : ℂ ≃+* Cp p}

-- Variant of OAI.NumberTheory.ShaFiniteness.rho_inertia; here we only want this for an integral affine point.
lemma close_integral (good : E.Good p) {g : AutC} {P}
    (hg : ∀ x ∈ L, (World.fin e).v x ≤ 1 → (World.fin e).v (g x-x) < 1)
    (hd : P ∈ Defined E L) (hp : E.rho (.fin e) P = 1) :
    E.rho (.fin e) (E.auto g P - P) < 1 := by
  obtain ⟨x,y⟩ := mem_defined.mp hd
  obtain ⟨ix,iy⟩ := E.xy_int _ hp
  have hx := hg _ x ix
  have h : E.rho (.fin e) (E.auto g P) = 1 := by
    rw [Model.rho_eq_one,E.auto_x]
    exact ⟨(map_ne_zero_iff _ (E.auto g).injective).mpr (by mist only [hp]), by mist only [ix,hx]⟩
  have b := E.xy_lower _ h hp
  rw [good.unit, Real.sqrt_one, one_mul, E.auto_x, E.auto_y] at b
  exact b.trans_lt (max_lt hx (hg _ y iy))

lemma inertia_eval {K' : Type*} [Field K'] [NumberField K']
    {σ τ : Gal(K'/ℚ)} {v : FinEmb K' p}
    (h : IsInertia v (σ * τ⁻¹)) (x : K') (hx : ‖v (τ x)‖ ≤ 1) :
    ‖v (σ x) - v (τ x)‖ < 1 ∧ ‖v (σ x)‖ ≤ 1 := by
  have he : ‖v (σ x) - v (τ x)‖ < 1 := by simpa using h (τ x) hx
  exact ⟨he, by simpa using
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le he.le hx)⟩

variable [NumberField K] [IsGalois ℚ K]
    {v : FinEmb K p} {τ : Gal(K/ℚ)} (A : Arena E u K)

abbrev Circle (v : FinEmb K p) (τ : Gal(K/ℚ)) :=
  {σ : Gal(K/ℚ) // IsInertia v (σ * τ⁻¹)}

def Circle.base (v : FinEmb K p) (τ : Gal(K/ℚ)) : Circle v τ :=
  ⟨τ, by simp [IsInertia]⟩

/-- The polynomial used to pair against the gauge rows. -/
def rowVar (x : ℂ) : ℂ[X] := C x * (1 + X)

def Circle.node (σ : Circle v τ) := rowVar (A.h σ.val : ℂ)

lemma h_norm (e : ℂ ≃+* Cp p) (σ : Gal(K/ℚ)) :
    (World.fin e).v (A.h σ : ℂ) = 1 :=
  A.theta_unit _ ((e.toRingHom.comp K.val.toRingHom).comp (σ⁻¹ : Gal(K/ℚ)))

lemma node_poly (e : ℂ ≃+* Cp p) (σ : Circle v τ) :
    Circle.node A σ ∈ polys (slice K e) :=
  mul_mem (polys.c ⟨Subtype.property _, (h_norm A e _).le⟩) (add_mem (one_mem _) polys.x)

lemma h_close (he : ∀ x : K, e x = v (τ x)) (σ : Circle v τ) :
    (World.fin e).v ((A.h σ.val : ℂ) - A.h τ) < 1 := by
  change ‖e _‖ < 1
  have hn := inertia_eval σ.property (A.h σ.val)
    (by rw [← he]; exact (h_norm A e _).le)
  rw [map_sub, he, he, norm_sub_rev]
  simpa [Arena.h] using hn.1

include A in
private lemma shift_three (good : E.Good p) (e : ℂ ≃+* Cp p) (P : Pt) :
    ∃ U ∈ Defined E K, E.rho (.fin e) ((P+U)+(P+U)) = 1 ∧
      ∀ g : AutC, (∀ x ∈ K, (World.fin e).v x ≤ 1 → (World.fin e).v (g x-x) < 1) →
        E.auto g U = U := by
  by_cases h : E.rho (.fin e) (P+P) = 1
  · exact ⟨0,zero_mem _,by simpa, by simp⟩
  let U := (5:ℕ) • A.b15
  have hu : U ∈ Defined E K := nsmul_mem A.b15_mem _
  have hv : U ∈ grid 3 := by
    rw [mem_grid]
    unfold U
    rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero,A.b15_order]; decide
  have h3 := (World.v_nat_unit e 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
    (lt_of_lt_of_le (by decide) good.1))
  have h2 := E.rho_grid_unit _ h3 (add_mem hv hv) (by
    rw [← two_smul ℕ]
    unfold U
    rw [← mul_smul, Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero,A.b15_order]; decide)
  refine ⟨U,hu,?_,?_⟩
  · rw [show (P+U)+(P+U) = (P+P)+(U+U) by abel]
    mist only [h,h2]
  intro g hg
  rw [← sub_eq_zero]
  by_contra hn
  have h' : E.auto g U ∈ grid 3 := by rw [mem_grid, ← map_nsmul, mem_grid.mp hv, map_zero]
  exact (close_integral good hg hu (by mist only [h2])).ne
    (E.rho_grid_unit _ h3 (sub_mem h' hv) hn)

variable {A} {z : Gal(K/ℚ) → Pt}

def Still (v : FinEmb K p) (τ : Gal(K/ℚ)) (z : Gal(K/ℚ) → Pt) : Prop :=
  ∀ σ, IsInertia v (σ * τ⁻¹) → z σ = z τ

theorem ram_track (need : A.Need p) (hd : ∀ σ, z σ ∈ Defined E K)
    (hf : Still v τ z ∨ A.Follows v τ z) :
    ∃ e : ℂ ≃+* Cp p, (∀ x : K, e x = v (τ x)) ∧
      ∃ a : Circle v τ → Option (Arc E K),
        (Still v τ z → ∀ σ, a σ = none) ∧
        (dial A e need (hd τ)).Track (fun σ => z σ.val) (Circle.node A) a := by
  by_cases hs : Still v τ z
  · obtain ⟨e,he⟩ := extendFinite (K := K) (v.comp τ)
    exact ⟨e,he,_,fun _ _ => rfl, Dial.still _ (fun σ => hs _ σ.property)
      (dial A e need (hd τ)).mem (hd τ) (node_poly A e)⟩
  obtain ⟨e,he,L,hL,P,hP,g,hg,hz,gen⟩ := hf.resolve_left hs
  have gen' (x) (hx : x ∈ L) (h : (World.fin e).v x ≤ 1) :
      ∃ f ∈ polys (ball e), ∀ σ : Circle v τ, Polynomial.eval (A.h σ.val : ℂ) f = g σ.val x := by
    obtain ⟨f,hf,he⟩ := gen x hx h
    exact ⟨f, polys.mem.mpr hf,fun σ => he _ σ.property⟩
  have inertia (σ : Circle v τ) (x) (hx : x ∈ L) (h : (World.fin e).v x ≤ 1) :
      (World.fin e).v (g σ.val x-x) < 1 := by
    obtain ⟨f,hf,h⟩ := gen' x hx h
    have eq : f.eval (A.h τ : ℂ) = x := (h (Circle.base v τ)).trans (hg x hx)
    rw [← h, ← eq]
    exact (eval_close hf (h_norm A e _).le (h_norm A e _).le).trans_lt (h_close A he σ)
  obtain ⟨U,hu,hfar,hfix⟩ := shift_three A need.good e P
  have hW := add_mem hP (Defined.mono hL hu)
  have diff (σ : Circle v τ) :
      z σ.val - z τ = E.auto (g σ.val) (P+U) - (P+U) := by
    rw [map_add, hfix _ (fun x hx => inertia σ x (hL hx)), add_sub_add_right_eq_sub]
    exact hz _ σ.property
  let D := dial A e need (hd τ)
  have hr : E.rho (.fin e) (P+U) = 1 := by mist only [hfar]
  have hm (σ : Circle v τ) : z σ.val ∈ D.disk := by
    change E.rho (.fin e) (z σ.val - z τ) < 1
    rw [diff]
    exact close_integral need.good (inertia σ) hW hr
  let B : Dial E L e :=
    ⟨need.good,z τ,P+U-z τ,sub_mem hW (Defined.mono hL (hd τ)),by simpa⟩
  obtain ⟨f,hf,h⟩ := gen' _ (mem_defined.mp hW).1 (E.xy_int _ hr).1
  have val (σ : Circle v τ) : B.coord.eval (z σ.val) = f.eval (A.h σ.val : ℂ) := by
    rw [h, ← E.auto_x, B.eval]
    rw [show z σ.val + B.a = (z σ.val-z τ) + (P+U) by dsimp [B]; abel,
      diff, sub_add_cancel]
  have clean : B.disk.Clean L D.coord :=
    ⟨(FF.based_x L).shift (Defined.mono hL D.defined), D.clean.holds⟩
  obtain ⟨r,hR,h⟩ := B.through_eval (z := fun σ : Circle v τ => z σ.val)
    hm (fun σ => Defined.mono hL (hd _)) clean
  have hR' : r ∈ polys (ball e) := polys.mem.mpr fun i => (polys.cf hR i).2
  have eq (σ : Circle v τ) : (r.comp f).eval ((Circle.node A σ).eval 0) =
      D.coord.eval (z σ.val) := by simp [Circle.node,rowVar,h,val]
  have h1 (σ : Circle v τ) : (derivative (Circle.node A σ)).eval 0 ≠ 0 := by
    have hn : (A.h σ.val : ℂ) ≠ 0 := (World.fin e).v.pos_iff.mp (by rw [h_norm]; exact one_pos)
    simpa [Circle.node,rowVar] using hn
  obtain ⟨a,ha⟩ := D.track (z := fun σ : Circle v τ => z σ.val) hm (fun σ => hd _)
    (node_poly A e) h1 (polys.comp hR' hf) eq
  exact ⟨e,he,a,fun h => (hs h).elim,ha⟩

end OAI.NumberTheory.ShaFiniteness.Jets

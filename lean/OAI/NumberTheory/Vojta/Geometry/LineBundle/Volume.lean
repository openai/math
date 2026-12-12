module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Vojta.Geometry.Scheme.IntegralSaturation
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension

/-!
# Volume criterion for bigness

To further pin down the hypothesis "big" in Theorem A (even on
non-projective proper varieties), here is the bridge with maximal
growth of the dimension of global sections. We work on any proper
integral variety in characteristic zero.

We formulate the numerical condition without real limits: `h⁰(mL)` is
frequently bounded below by a positive constant times `m^dim`. We
also prove that then this lower bound holds eventually (changing
constant). See `big_iff_volume`, `volume_of_big`.

Proof sketch. For big L, lower-bound using a transcendence basis and
expressing it by ratios of sections. For non-big L (say L effective),
there is a rational function f transcendental over all ratios.
Spanning global sections of mL times `1,f,...,f^m` inside the function
field thus gives a space of dimension `(m+1) h⁰(mL)`. But this space
still grows at most like `m^dim`, by a box estimate using properness to
control denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Volume

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence LineBundle
open Module

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Sp K) (L : X.Line)

@[expose] public def sections :
    letI := π.spFn.toAlgebra; Submodule K X.Fn :=
  letI := π.spFn.toAlgebra
  { carrier := {a | ∃ s : X.Raw, L.Reg s ∧ X.atGen s = a}
    zero_mem' := ⟨_, reg_zero _, map_zero _⟩
    add_mem' := by
      rintro _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩
      exact ⟨_, hs.add ht, map_add ..⟩
    smul_mem' := by
      rintro c _ ⟨s, hs, rfl⟩
      refine ⟨_, fun x => (hs x).left_mul (X.regAt_𝒪.mpr (π.regAt_spCoord c x)), ?_⟩
      rw [Algebra.smul_def, map_mul]; rfl }

@[expose] public def h0 : ℕ :=
  letI := π.spFn.toAlgebra; finrank K (sections π L)

/-- Dimension as a natural number (finite on varieties). -/
@[expose] public def dim (X : Scheme.{0}) : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

variable [IsProper π]

include π in
public lemma coe_dim : (dim X : WithBot ℕ∞) = topologicalKrullDim X := by
  let x := genericPoint X
  unfold dim
  rw [Scheme.dim_eq_height (x := x) (fun _ => (genericPoint_spec X).specializes trivial)]
  exact_mod_cast ENat.natCast_toNat (π.height_lt_top x).ne

private lemma trdeg :
    letI := π.spFn.toAlgebra; Algebra.trdeg K X.Fn = dim X := by
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

private lemma frame_bound (V : ValuationSubring X.Fn)
    (x : X.pt V) (hx : x.map (algebraMap V X.Fn) = X.ptFn)
    {u : X.Rawˣ} (hu : L.RegAt x.support u.val)
    {n : ℕ} {s : X.Raw} (hs : (L^n).Reg s) :
    ∃ z ∈ V, X.atGen s = X.atGen u.val ^ n * z := by
  let r : X.Raw := ((u^n)⁻¹).val * s
  have h : (L^n).RegAt x.support (u^n).val := hu.pow n
  have hr : X.RegAt x.support r := h.frame_iff'.mp (hs _)
  refine ⟨X.atGen r, ?_, ?_⟩
  · rw [← X.eval_ptFn, ← hx, Scheme.pt.eval_map_of_reg _ _ _ hr]
    exact (x.eval r).property
  · rw [← map_pow, ← map_mul]
    exact congrArg X.atGen (Units.mul_inv_cancel_left (u^n) s).symm

variable [CharZero K]

private lemma box (f : X.Fn) :
    letI := π.spFn.toAlgebra
    ∃ W : Submodule K X.Fn, W.FG ∧
      ∀ n, ∀ a ∈ sections π (L^n), ∀ i ≤ n, a*f^i ∈ W^(n+1) := by
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  have := QuasiCompact.compactSpace_of_compactSpace π
  choose u hu using L.exists_frame'
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | L.RegAt y (u x).val}) (fun x _ => (hu x).eventually)
  let g (x : X) := X.atGen (u x).val
  obtain ⟨W, hW, hb⟩ := saturation (K := K)
    ((s.finite_toSet.image g).union (s.finite_toSet.image (fun x => g x*f)))
  refine ⟨W, hW, ?_⟩
  rintro n _ ⟨t, ht, rfl⟩ i hi
  apply hb
  intro V hV
  obtain ⟨p, hp⟩ := π.extends_ptFn V hV
  obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p.support))
  obtain ⟨z, hz, he⟩ := frame_bound L V p hp hv ht
  change X.atGen t = g x ^ n * z at he
  rw [he]
  by_cases h : f ∈ V
  · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem h i), mul_assoc ..⟩
  · have nz : f ≠ 0 := fun e => h (by rw [e]; exact V.zero_mem)
    have hm := (V.mem_or_inv_mem f).resolve_left h
    refine ⟨_, Or.inr ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem hm (n-i)), ?_⟩
    rw [mul_pow, mul_mul_mul_comm _ (f ^ n), inv_pow,
      ← pow_sub₀ f nz (Nat.sub_le ..), Nat.sub_sub_self hi]

public lemma finite_sections :
    letI := π.spFn.toAlgebra; Module.Finite K (sections π L) := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L 0
  have := Module.Finite.iff_fg.mpr (hW.pow 2)
  have incl : sections π L ≤ W^2 := by
    intro x hx
    simpa using hw 1 x (by simpa) 0 (by decide)
  exact Submodule.finiteDimensional_of_le incl

public lemma eff_iff : Eff L ↔ 0 < h0 π L := by
  let := π.spFn.toAlgebra
  have := finite_sections π L
  rw [h0, eff_iff_atGen, finrank_pos_iff, Submodule.nontrivial_iff_ne_bot,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨_, hs, h⟩ => ⟨_, ⟨_, hs, rfl⟩, h⟩, fun ⟨_, ⟨_, hs, rfl⟩, h⟩ => ⟨_, hs, h⟩⟩

private lemma mon_ind {R F ι : Type} [Field R] [Field F] [Algebra R F] [Fintype ι]
    {x : ι → F} (h : AlgebraicIndependent R x) :
    LinearIndependent R (fun a : ι → ℕ => ∏ i, x i ^ a i) := by
  have := ((MvPolynomial.basisMonomials ι R).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr h)).comp
    Finsupp.equivFunOnFinite.symm Finsupp.equivFunOnFinite.symm.injective
  simpa [Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype] using this

private lemma nonmax {f : X.Fn} (hf : Transcendental (ratioField L) f) :
    ∃ C : ℕ, ∀ n : ℕ, (n+1) * h0 π (L^n) ≤ C * (n+2)^dim X := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L f
  obtain ⟨C, hC⟩ := growth hW (trdeg π).le
  refine ⟨C, fun n => le_trans ?_ (hC (n+1))⟩
  let U := sections π (L^n)
  have : Module.Finite K U := finite_sections ..
  have := Module.Finite.iff_fg.mpr (hW.pow (n+1))
  let g : (Fin (n+1) → U) →ₗ[K] ↥(W^(n+1)) :=
    { toFun := fun a => ⟨∑ i, (a i).val * f^i.val,
        sum_mem fun i _ => hw _ _ (a i).property _ (Nat.le_of_lt_succ i.isLt)⟩
      map_add' := fun _ _ => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by simp [Finset.smul_sum]) }
  rw [show (n+1) * _ = finrank K (Fin (n+1) → U) by
    rw [finrank_pi_fintype]; simp [h0, U]]
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have eq : ∑ i, (a i).val * f^i.val = 0 := congrArg Subtype.val ha
  funext j
  apply Subtype.ext
  change (a j).val = 0
  by_contra nz
  let R := ratioField L
  have hi : LinearIndependent R (fun i : Fin (n+1) => f^i.val) := by
    have hind : AlgebraicIndependent R (fun _ : Unit => f) :=
      algebraicIndependent_unique_type_iff.mpr hf
    simpa [Function.comp_def] using (mon_ind hind).comp
      (fun i : Fin (n+1) => fun _ => i.val)
      (fun _ _ e => Fin.ext (congrFun e ()))
  let b (i : Fin (n+1)) : R := ⟨(a j).val⁻¹ * (a i).val, by
    obtain ⟨s, hs, es⟩ := (a j).property
    obtain ⟨t, ht, et⟩ := (a i).property
    exact ⟨n, s, t, hs, ht, by rwa [es],
      by rw [es, et, mul_right_comm, inv_mul_cancel₀ nz, one_mul]⟩⟩
  have h : ∑ i, b i • f^i.val = 0 := by
    change ∑ i, (a j).val⁻¹ * (a i).val * f^i.val = 0
    simp only [mul_assoc, ← Finset.mul_sum, eq, mul_zero]
  have hj : (a j).val⁻¹ * (a j).val = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.mp hi b h j)
  exact mul_ne_zero (inv_ne_zero nz) nz hj

omit [CharZero K] in
private lemma lower (h : Big L) :
    letI := π.spFn.toAlgebra
    ∀ (x : Fin (dim X) → X.Fn),
      ∃ m > 0, ∀ n ≥ m, ∃ z : X.Fn, z ≠ 0 ∧
        ∀ a : Fin (dim X) → ℕ, (∀ i, a i ≤ n/m) →
          z * ∏ i, x i ^ a i ∈ sections π (L^n) := by
  let := π.spFn.toAlgebra
  intro x
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let s (a : Fin (dim X) → Fin 2) := ∏ i, x i ^ (a i).val
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (h.eventually_ratios 1 (Set.finite_range s)))
  simp only [mul_one] at hm
  have mp := (hm m le_rfl).1
  refine ⟨m, mp, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 2 * m
    · obtain ⟨t, -, hnz, ht⟩ := (hm n hn).2
      refine ⟨_, hnz, fun a ha => ?_⟩
      have bd : n/m < 2 := (Nat.div_lt_iff_lt_mul mp).mpr hlt
      rw [mul_comm]
      exact ht _ ⟨fun i => ⟨a i, lt_of_le_of_lt (ha i) bd⟩, rfl⟩
    · obtain ⟨z, nz, hz⟩ := ih (n-m) (by omega) (by omega)
      obtain ⟨w, nw, hw⟩ := ih m (by omega) le_rfl
      refine ⟨z*w, mul_ne_zero nz nw, fun a ha => ?_⟩
      have div : n/m = (n-m)/m+1 := by
        rw [← Nat.add_div_right _ mp, Nat.sub_add_cancel hn]
      obtain ⟨u, hu, eu⟩ :=
        hz (fun i => a i - 1) (fun i => Nat.sub_le_iff_le_add.mpr ((ha i).trans_eq div))
      obtain ⟨v, hv, ev⟩ := hw (fun i => min (a i) 1)
        (fun i => by rw [Nat.div_self mp]; omega)
      rw [← Nat.sub_add_cancel hn, pow_add]
      refine ⟨u*v, hu.mul hv, ?_⟩
      rw [map_mul, eu, ev, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        rw [← pow_add, show a i - 1 + min (a i) 1 = a i by omega]

public theorem volume_of_big (h : Big L) :
    ∃ C : ℕ, ∀ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L^n) := by
  let := π.spFn.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K X.Fn
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans (trdeg π))
  let x := Subtype.val ∘ e.symm
  have hx : AlgebraicIndependent K x := hs.1.comp _ e.symm.injective
  obtain ⟨m, mp, hm⟩ := lower π L h x
  refine ⟨m^dim X, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨z, nz, hz⟩ := hm n hn
  have := finite_sections π (L^n)
  let v (a : Fin (dim X) → Fin (n/m+1)) : sections π (L^n) :=
    ⟨_, hz (fun i => (a i).val) (fun i => Nat.le_of_lt_succ (a i).isLt)⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp
      ((LinearMap.mulLeft K z⁻¹).comp (sections π (L^n)).subtype)
    change LinearIndependent K (fun a : Fin _ → Fin (n/m+1) =>
      z⁻¹ * (z * ∏ i, x i ^ (a i).val))
    simp only [inv_mul_cancel_left₀ nz]
    exact (mon_ind hx).comp (fun (a : Fin (dim X) → Fin (n/m+1)) i => (a i).val)
      (fun _ _ he => funext fun i => Fin.ext (congrFun he i))
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  refine le_trans ?_ (Nat.mul_le_mul_left _ hle)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left
    (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul mp).mp (by simp) |>.le) _

/-- Big iff h⁰ grows like `m^dim` (lower bound infinitely often). -/
public theorem big_iff_volume :
    Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L^n) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := volume_of_big π L h
    exact ⟨C, hC.frequently⟩
  · rintro ⟨C, h⟩
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    rw [big_iff]
    constructor
    · obtain ⟨n, hn, hp⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
      exact ⟨n, hp, (eff_iff π _).mpr (Nat.pos_of_mul_pos_left
        (lt_of_lt_of_le (pow_pos hp _) hn))⟩
    · constructor
      intro f
      by_contra hf
      obtain ⟨B, hB⟩ := nonmax π L hf
      obtain ⟨n, hn, hp⟩ := (h.and_eventually
        (eventually_gt_atTop (C*(B*3^dim X)))).exists
      have hle : (n+2)^(dim X) ≤ 3^(dim X) * n^(dim X) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have bad := Nat.mul_le_mul_left (n+1) hn
      rw [mul_left_comm (n+1) C] at bad
      have h' := bad.trans (Nat.mul_le_mul_left _ ((hB n).trans (Nat.mul_le_mul_left _ hle)))
      rw [← mul_assoc B, ← mul_assoc C] at h'
      have := Nat.le_of_mul_le_mul_right h' (pow_pos (by omega) _)
      omega

end OAI.NumberTheory.Vojta.Geometry.Volume

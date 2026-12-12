module

public import OAI.NumberTheory.Transcendence.Curves.GM.Basis
public import OAI.NumberTheory.Transcendence.Curves.GM.Cover
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LogData

/-!
# The Galois action on Gm-paths

In aligned bases for the path module of words of length ≤ 1 (thus
comparison matrix the Kummer matrix), Galois acts at every finite
level n by the affine-linear substitution `z ↦ χ*z + c` given
by the cyclotomic character and Kummer cocycle.

We compare the letter coefficient of Betti paths with transport on the
nth-root cover. The computation does not require a presentation
of the entire profinite π₁ or any spanning theorem by loops.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Matrix Complex PadicLogarithms

variable [CurveTopo] [Perfect] [FreeLine]

section

variable {k : Type} [Field k] {ι : k →+* ℂ}
  {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}

/-- Transport on a cover with nth root, evaluated on pro-paths upstairs. -/
theorem transport_map
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    {x y : Sol ι B} (h : Aligned b (B.proj ι x) (B.proj ι y) ℓ)
    (p : ProPath x y) :
    y r = x r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 (p.map (B.proj ι)) [()]) : ℂ)) := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq continuous_const <| continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology
      (f := fun a => (tateChar n a : ℂ))).comp (by fun_prop)
  | of p =>
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have H := root_transport (γ.map (B.proj ι).continuous) n
        (fun s => γ s r) ((Sol.continuous_apply _).comp γ.continuous) (fun s => by
          rw [← map_pow, hr]; rfl)
      rw [γ.target, γ.source, h.log_eq] at H
      rw [H, ProPath.map_of, b.proBetti_of,
        ← b.map_betti (Int.castRingHom (ZMod n)), Series.map_apply,
        Int.coe_castRingHom, coe_tateChar_intCast, ← exp_add]
      rw [add_div, add_comm]
      rfl

/-- Transport on a cover with nth root. -/
theorem Aligned.transport {x y : Sol ι (R k)} (h : Aligned b x y ℓ)
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    (p : ProPath x y) (u : B.Fiber x) :
    B.tr p u r = u r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) := by
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  have hu : Aligned b (B.proj ι (B.point u)) (B.proj ι (B.point (B.tr p u))) ℓ := by
    simpa [B.proj_point]
  have e := transport_map B n r hr hu q
  rw [hq, b.proBetti_cast] at e
  exact e

omit [CurveTopo] [Perfect] [FreeLine] in
theorem exists_finEt [CharZero k] (ι : k →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ (B : FinEt k (R k)) (r : B), r ^ n = algebraMap (R k) B (t k) ∧
      ∃ u : B.Fiber ((base k).extend ι), u r = 1 := by
  obtain ⟨A, r, hr, q, hq⟩ := exists_root_cover k n
  let B : FinEt k (R k) := {carrier := A}
  refine ⟨B, r, hr, B.fiberEquiv _ ⟨q.extend ι, ?_⟩, ?_⟩
  · apply ext ι
    change ι (q A.t) = _
    simp [← hr, hq]
  · change ι (q r) = 1
    simp [hq]

theorem Aligned.conj_transport [CharZero k] {y : Sol ι (R k)}
    (h : Aligned b ((base k).extend ι) y ℓ)
    {p p' : ProPath ((base k).extend ι) y} {σ : Gal(ℂ/ℚ)} (hp : ProPath.GalRel σ p p')
    (n : ℕ) [NeZero n] :
    σ (exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) =
      exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p' [()]) : ℂ) := by
  obtain ⟨B, r, hr, u, hu⟩ := exists_finEt ι n
  have e := hp.tr B (Sol.Conj.conj σ hp.source u) r
  erw [h.transport B n r hr, h.transport B n r hr, Sol.conj_apply, hu, map_one,
    one_mul, one_mul] at e
  exact e

end

variable [ProGalois] {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type*}
    (L : LogData K ι) (i : ι)

variable {y : Sol (RingHom.id K) (R K)}
    {b : PathBasis (Sol (algebraMap K ℂ) (R K)) Unit}
    (h : Aligned b ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (L.ell i))

include h in
theorem proBetti_gal (n : ℕ) [NeZero n] (σ : GK K)
    (p : ProPath ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    b.proBetti (ZMod n) 1 (ProPath.galK (base K) y σ p) [()] =
      (modCyc n σ).val * b.proBetti (ZMod n) 1 p [()] + L.kum n σ i := by
  have e := h.conj_transport (ProPath.galK_rel (base K) y σ p (galRes_liftGQ _)) n
  rw [← L.coe_root, map_mul, liftGQ_apply, liftGQ_apply, L.gal_root,
    gal_tateChar] at e
  apply injective_tateChar
  refine mul_left_cancel₀ (L.root_ne_zero n i) ?_
  rw [add_comm, AddChar.map_add_eq_mul, ← mul_assoc]
  exact Subtype.ext e.symm

include h in
theorem gal_matrix (n : ℕ) [NeZero n] (σ : GK K) :
    (GeneralLinearGroup.map (ZHat.mod n) (b.gal 1 (base K) y σ)).val =
      Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  apply b.matrix_ext_pro ((base K).extend _) (y.extend _)
  intro p
  rw [b.map_gal_proBetti _ _ _ (ZHat.continuous_mod _)]
  funext w
  rw [mulVec, dotProduct, sumWord]
  have H (q : ProPath ((base K).extend _) (y.extend _)) : b.proBetti (ZMod n) 1 q [] = 1 :=
    b.aug_proBetti (R := ZMod n) (n := 1) q
  cases w using casesWord <;> simp [Series.coeff_eq, proBetti_gal L i h, H]

/-- Frame with prescribed comparison and all finite-level Galois matrices. -/
theorem exists_frame (h : L.alpha i = 1 → L.ell i = 0) :
    ∃ F : PathFrame K (R K) Unit,
      F.x = base K ∧ F.yc (t K) = L.alpha i ∧ F.ω = forms K ∧
      (F.vertex 1).P = (matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : GK K),
        (GeneralLinearGroup.map (ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  let j := algebraMap K ℂ
  let x := base K
  let z : K := ⟨_, L.mem i⟩
  have hz : z ≠ 0 :=
    fun e => L.alpha_ne_zero i (Subtype.ext (congrArg j e))
  let y := pt (RingHom.id K) z hz.isUnit
  have hx : x.extend j (t K) = 1 := by simp [x]
  have hy : y.extend j (t K) = L.alpha i := by simp [y, j, z]
  obtain ⟨b, hb⟩ := exists_aligned (x := x.extend j) (y := y.extend j)
    (ℓ := L.ell i) (by rw [L.exp_ell, hx, hy, div_one])
    (fun e => h (Subtype.ext (by rw [← hy, ← e, hx]; rfl)))
  exact ⟨⟨x, y, b, forms K, poleDlog_basis (puncture K) j⟩, rfl, hy, rfl, hb, gal_matrix L i hb⟩

end OAI.NumberTheory.Transcendence.Curves.GM

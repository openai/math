module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.End

@[expose] public section

/-! # Finite-turn endpoint approximants

To use the diagonal endpoint in analytic families we need finite
Laurent formulas (monomials, even) giving the frames through each finite
depth. `early` approximates the endpoint by turning each leg a finite
number of times and putting the endpoint after those turns at the lift
of its reduction. This is accurate through any depth to which the
turned tags agree with p.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

section Abstract

variable {G H E Leg : Type} [CommGroup G] [CommGroup H] {n : ℕ}
  [Fintype Leg] (θ : Equiv.Perm E) (c : Leg → Cochar n E) (D : Cochar n E)

/-- Finite monomial formula given the first few Frobenius translates of tags. -/
def early (k : Leg → ℤ) (p : G) (Z : Leg → ℤ → G) : DVec n E G :=
  powv p (-(D + disp c θ k)) * ∏ i, oprod
    (fun t => powv (Z i t) (shift (θ ^ t) (c i))) (k i)

theorem vmap_early (k : Leg → ℤ) (p : G) (Z : Leg → ℤ → G) (f : G →* H) :
    vmap f (early θ c D k p Z) = early θ c D k (f p) (fun i t => f (Z i t)) := by
  simp [early,map_oprod,vmap_powv]

theorem early_congr {k : Leg → ℤ} (hk : 0 ≤ k) (p : G) {Z Z' : Leg → ℤ → G}
    (h : ∀ i, ∀ t ∈ Set.Ico 0 (k i), Z i t = Z' i t) :
    early θ c D k p Z = early θ c D k p Z' := by
  unfold early
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [oprod_nonneg _ (hk i), oprod_nonneg _ (hk i)]
  exact Finset.prod_congr rfl fun t ht => by rw [h i t (Finset.mem_Ico.mp ht)]

theorem recut_early (k : Leg → ℤ) (p : G) (z : Leg → G) (F : MulAut G) :
    recut (vfrob θ F) (factors c z) (early θ c D k p (fun i t => (F ^ t) (z i))) k =
      powv p (-(D + disp c θ k)) := by
  simp [recut,early,zpow_vfrob,factors,vfrob_powv]

theorem vmap_vertex (f : G →* H) (z : Leg → G) (x : DVec n E G) (s : Finset Leg) :
    vmap f (vertex (factors c z) x s) = vertex (factors c (f ∘ z)) (vmap f x) s := by
  classical
  simp [vertex,factors,vmap_powv]

end Abstract

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

def pu : (Frame p K)ˣ :=
  Units.map Frame.of.toMonoidHom (Laurent.pu p (unitBall K))

lemma pu_val : (pu : (Frame p K)ˣ).val = p :=
  map_natCast Frame.of _

lemma red_pu : red pu = Laurent.pu p (resField K) := Units.ext (by
  change Frame.red p K (Units.val pu) = p
  rw [pu_val,map_natCast])

lemma FF_pu : FF pu = (pu : (Frame p K)ˣ) := Units.ext (by
  change Frame.frob _ = _
  rw [pu_val,map_natCast])

abbrev Thick (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] (s : ℝ) := Frame p K ⧸ Frame.ideal p K s

abbrev trim (s : ℝ) : (Frame p K)ˣ →* (Thick p K s)ˣ :=
  Units.map (Ideal.Quotient.mk _).toMonoidHom

/-- Congruence uniqueness for the Lang endpoint. -/
class DiagApprox : Prop where
  eq {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] {n : ℕ} {E Leg : Type} [Finite E] [Fintype Leg]
    {θ : Equiv.Perm E} {c : Leg → Cochar n E} {z z' : Leg → (Frame p K)ˣ} {D : Cochar n E}
    {x x' : DVec n E (Frame p K)ˣ} {s : ℝ} :
    IsEnd θ c z D x → IsEnd θ c z' D x' → (∀ i, trim s (z i) = trim s (z' i)) →
      vmap (trim s) x = vmap (trim s) x'

variable {n : ℕ} {E Leg : Type} [Fintype Leg]
  {θ : Equiv.Perm E} {c : Leg → Cochar n E} {D : Cochar n E} {z : Leg → (Frame p K)ˣ}

theorem isEnd_pu (h : GoodD θ c D) :
    IsEnd θ c (fun _ => (pu : (Frame p K)ˣ)) D (powv pu (-D)) :=
  ⟨closed_red _ _ _ _ FF_pu D h, by rw [vmap_powv,red_pu]⟩

variable [Finite E] [DiagLaw]

theorem endpoint_pu (h : GoodD θ c D) :
    endpoint θ c (fun _ => (pu : (Frame p K)ˣ)) D = powv pu (-D) :=
  (isEnd_pu h).endpoint_eq

variable [DiagApprox] {s : ℝ} {k : Leg → ℤ}

/-- Accuracy condition on the turn bound (per-leg). -/
def Early (z : Leg → (Frame p K)ˣ) (s : ℝ) (k : Leg → ℤ) : Prop :=
  ∀ i, trim s ((FF ^ k i) (z i)) = trim s pu

/-- Endpoint approximated through depth s. -/
theorem early_eq (hz : Clean z) (h : GoodD θ c D) (hk : Early z s k) :
    vmap (trim s) (early θ c D k pu (fun i t => (FF ^ t) (z i))) =
      vmap (trim s) (endpoint θ c z D) := by
  have e := (DiagApprox.eq ((isEnd hz h).recut hz k) (isEnd_pu (h.fold k)) hk).symm
  nth_rw 1 [← recut_early _ _ _ k _ z FF] at e
  rw [recut,recut,map_div,map_div,div_left_inj] at e
  exact e

/-- After evaluation in any quotient of the units at depth s, e.g. modulo
integral units, giving congruence control without rigidifying generators. -/
theorem map_endpoint {G : Type} [CommGroup G] (hz : Clean z) (h : GoodD θ c D)
    (hk : Early z s k) (f : (Thick p K s)ˣ →* G) :
    vmap (f.comp (trim s)) (endpoint θ c z D) =
      early θ c D k (f (trim s pu)) (fun i t => f (trim s ((FF ^ t) (z i)))) := by
  change vmap f (vmap (trim s) (endpoint θ c z D)) = _
  rw [← early_eq hz h hk, vmap_early,vmap_early]

theorem map_endpoint_eq {G : Type} [CommGroup G] {z' : Leg → (Frame p K)ˣ}
    (hz : Clean z) (hz' : Clean z') (h : GoodD θ c D)
    (hk0 : 0 ≤ k) (hk : Early z s k) (hk' : Early z' s k)
    (f : (Thick p K s)ˣ →* G)
    (he : ∀ i, ∀ t ∈ Set.Ico 0 (k i),
      f (trim s ((FF ^ t) (z i))) = f (trim s ((FF ^ t) (z' i)))) :
    vmap (f.comp (trim s)) (endpoint θ c z D) =
      vmap (f.comp (trim s)) (endpoint θ c z' D) := by
  rw [map_endpoint hz h hk,map_endpoint hz' h hk']
  exact early_congr _ _ _ hk0 _ he

omit [DiagLaw] [DiagApprox]

lemma trim_iff {x y : (Frame p K)ˣ} :
    trim s x = trim s y ↔ x.val - y.val ∈ Frame.ideal p K s :=
  Units.ext_iff.trans Ideal.Quotient.eq

lemma trim_antitone {x y : (Frame p K)ˣ} {d : ℝ} (hs : s ≤ d) (h : trim d x = trim d y) :
    trim s x = trim s y := trim_iff.mpr (Frame.ideal_anti hs (trim_iff.mp h))

lemma trim_FF {x y : (Frame p K)ˣ} :
    trim (p*s) (FF x) = trim (p*s) (FF y) ↔ trim s x = trim s y := by
  rw [trim_iff,trim_iff, ← Frame.frob_mem_ideal (s:=s),map_sub];rfl

lemma trim_FF_zpow {x y : (Frame p K)ˣ} (k : ℤ) :
    trim (p^k*s) ((FF ^ k) x) = trim (p^k*s) ((FF ^ k) y) ↔ trim s x = trim s y := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction k using int_ind with
  | zero => rw [zpow_zero,zpow_zero,one_mul];rfl
  | succ k => rw [add_comm,zpow_add₀ hp,zpow_add,zpow_one,zpow_one,
      mul_assoc,MulAut.mul_apply,MulAut.mul_apply,trim_FF]

omit [Fintype Leg] in
theorem early_of {d : ℝ} (hz : ∀ i, trim d (z i) = trim d pu)
    (hs : ∀ i, s ≤ p^(k i) * d) : Early z s k := by
  have h (t : ℤ) : (FF ^ t) pu = (pu : (Frame p K)ˣ) := by
    induction t using int_ind <;> simp [zpow_add,MulAut.mul_apply,FF_pu]
  intro i
  apply trim_antitone (hs i)
  rw [← h (k i)]
  exact (trim_FF_zpow _).mpr (hz i)

end OAI.NumberTheory.Langlands.LatticeModifications.Tori

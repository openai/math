/- Includes code from StateSpace.Step.Glow.AlgebraicFlagLaws (expanding on mist_high here)
and StateSpace.Laws.AlgebraicFlagLaws. Project credits throughout apply. -/

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.CarryBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Gate

/-!
# Displacement tests on approximate products

* Expose a core label `k` and an auxiliary hot statistic `f`:
  `ApproximationWitness t v k f δ`. Then a permutation acting on v
  has small cost if the new statistic and the core displacement
  can largely be predicted by the old statistic (`ApproximationWitness.pay`).
  This is a packaging of the ThermalShift mask estimate; here the factorization
  is allowed to be approximate.
* Two standard tests detecting cold low tail and hot high tail:
  swap with fresh cold, and shear into fresh hot.

Also the LowTest estimate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift

open Arena Hush Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable [Digit] {A : Arena} {t : Therm} {Ω X Y Z R S : Type}

def ApproximationWitness (t : Therm) (v : A Ω) {X R : Type} [AddCommGroup X] (k : Ω → X) (f : Ω → R)
    (δ : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Alphabet Y) (e : Ω ≃ X × Y) (g : Y → R) (x : A X),
    k = (fun a => (e a).1) ∧ f = (fun a => g (e a).2) ∧ Caps t.l t.u x ∧
      dist (run e v) (x ⊠ fresh A t g) ≤ δ

variable {v : A Ω} {δ ε : ℝ}

theorem toll_approx {p : Perm Ω} {x : A Ω} (h : dist v x ≤ δ) (g : toll x p ≤ ε) :
    toll v p ≤ 2*δ + ε := by
  have f := dist_triangle4 (run p v) (run p x) x v
  rw [dist_run, dist_comm x v] at f
  unfold toll at *
  linarith

namespace ApproximationWitness

variable [AddCommGroup X] {k : Ω → X} {f : Ω → R}

theorem pay [Arena.Facts] [A.FlagInterpolation] [Alphabet Ω] (h : ApproximationWitness t v k f δ)
    (p : Perm Ω) (g : due f (fun a => (k (p a) - k a, f (p a))) ≤ ε) :
    toll v p ≤ 2*δ + 4 * t.width * √ε := by
  obtain ⟨Y,I,e,s,x,rfl,rfl,hx,hd⟩ := h
  rw [← dist_run e.symm, undo] at hd
  have := A.alphabet x
  refine toll_approx hd ((mask t hx s e (undo' ..) p).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt g) (by have := t.width_nonneg; positivity)

theorem error (h : ApproximationWitness t v k f δ) (le : δ ≤ ε) : ApproximationWitness t v k f ε := by
  obtain ⟨Y,I,e,s,x,rfl,rfl,g,m⟩ := h
  exact ⟨_,I,e,s,x,rfl,rfl,g,m.trans le⟩

theorem importAlong (h : ApproximationWitness t v k f δ) (j : Y ≃ Ω) {w : A Y}
    (d : dist (run j w) v ≤ ε) :
    ApproximationWitness t w (k ∘ j) (f ∘ j) (ε+δ) := by
  obtain ⟨Z,I,e,s,x,rfl,rfl,g,m⟩ := h
  refine ⟨_,I,j.trans e,s,x,rfl,rfl,g,?_⟩
  rw [run_trans]
  exact (dist_triangle _ (run e v) _).trans (add_le_add ((dist_run ..).trans_le d) m)

theorem pack [Arena.Facts] {w : A Y} [AddCommGroup Z] {l : Y → Z} {g : Y → S}
    (h : ApproximationWitness t v k f δ) (i : ApproximationWitness t w l g ε) :
    ApproximationWitness t (v ⊠ w) (Prod.map k l) (Prod.map f g) (δ+ε) := by
  obtain ⟨_,_,e,s,x,rfl,rfl,hx,d⟩ := h
  obtain ⟨_,_,e',s',x',rfl,rfl,hx',d'⟩ := i
  refine ⟨_,inferInstance, (e.prodCongr e').trans (prodProdProdComm ..), Prod.map s s',
    x ⊠ x',rfl,rfl,hx.pack hx',?_⟩
  rw [fresh_prod, run_trans, run_prod, ← dist_run (prodProdProdComm _ _ _ _).symm, undo]
  refine le_trans ?_ ((dist_pack_le ..).trans (add_le_add d d'))
  refine le_of_eq (congrArg (dist _) ?_)
  state_circuit
  exact Equiv.ext fun _ => rfl

theorem core {x : A X} (hx : Caps t.l t.u x) :
    ApproximationWitness t x id (fun _ => ()) 0 := by
  refine ⟨Unit, inferInstance, (prodPUnit _).symm, (fun _ => ()), x,rfl,rfl,hx,?_⟩
  refine le_of_eq (dist_eq_zero.mpr ?_)
  rw [Subsingleton.elim (fresh A t (fun _ : Unit => ())) (vac (X := A.S))]
  state_circuit
  exact Equiv.ext fun _ => rfl

theorem extra [Alphabet Y] (h : ApproximationWitness t v k f δ) (g : Y → S) :
    ApproximationWitness t (v ⊠ fresh A t g) (k ∘ Prod.fst) (Prod.map f g) δ := by
  obtain ⟨_,_,e,s,x,rfl,rfl,hx,d⟩ := h
  refine ⟨_,inferInstance, (e.prodCongr (.refl Y)).trans (prodAssoc ..), Prod.map s g,
    x,rfl,rfl,hx,?_⟩
  rw [run_trans, run_prod, show run (Equiv.refl _) (fresh A t g) = _ from run_id _,
    fresh_prod, ← run_assoc, dist_run, dist_pack_right]
  exact d

theorem hot [Alphabet Y] (h : ApproximationWitness t v k f δ) :
    ApproximationWitness t (v ⊠ A.anchor Y t.u) (k ∘ Prod.fst) (Prod.map f id) δ := by
  rw [← fresh_id]
  exact h.extra _

theorem cold [Alphabet Y] (h : ApproximationWitness t v k f δ) :
    ApproximationWitness t (v ⊠ A.anchor Y t.l) (k ∘ Prod.fst) (Prod.map f (fun _ => ())) δ := by
  rw [← fresh_const t ()]
  exact h.extra _

end ApproximationWitness

open DigitBand

variable [Arena.Facts] [A.FlagInterpolation] [A.Fold] [DigitBand.CropFacts]
variable {ι : Type} [Finite ι] {B L H : DigitBand ι} {x : A (Labels B)}

theorem parcel_hi (p : B.Parts L H) (hx : Caps t.l t.u x)
    (h : p.SplitsHigh t x δ) :
    ApproximationWitness t x (fun a => (p.split a).1) (fun a => (p.split a).2) (2*δ) := by
  refine ⟨_,inferInstance, p.split, id, gradeQ p.split x, rfl,rfl,hx.gradeQ p.good,?_⟩
  rw [fresh_id, ← dist_run p.split.symm, undo]
  exact splitHigh_grade h

theorem parcel_lo (p : B.Parts L H) (hx : Caps t.l t.u x)
    (h : p.SplitsLow t x δ) :
    ApproximationWitness t x (fun a => (p.split a).2) (fun _ => ()) (2*δ) := by
  refine ⟨_,inferInstance, p.split.trans (prodComm ..), fun _ => (), gradeK p.split x,
    rfl,rfl,hx.gradeK p.good,?_⟩
  rw [fresh_const, run_trans, ← run_swap, dist_run, ← dist_run p.split.symm, undo]
  exact splitLow_grade h

/-! ## Low test with just a lower cap -/

theorem melts [Alphabet Y] (p : B.Parts L H) (hx : Lower t.l x)
    (h : p.SplitsLow t x δ) (g : Perm (Labels B × Y))
    (hg : ∀ a, (p.split (g a).1).2 = (p.split a.1).2) :
    toll (x ⊠ A.anchor Y t.l) g ≤ 4*δ := by
  let z := gradeK p.split x
  let w := p.splice (A.anchor _ t.l) z ⊠ A.anchor Y t.l
  have d : dist (x ⊠ A.anchor Y t.l) w ≤ 2*δ :=
    (dist_pack_right ..).trans_le (splitLow_grade h)
  rw [show 4*δ = 2*(2*δ)+0 by ring]
  refine toll_approx d ?_
  let e := ((p.split.trans (prodComm ..)).prodCongr (.refl Y)).trans (prodAssoc ..)
  have he : run e w = z ⊠ A.anchor _ t.l := by
    unfold e w DigitBand.Parts.splice
    rw [run_trans, run_prod, run_trans, undo', run_swap,
      show run (Equiv.refl _) (A.anchor Y t.l) = _ from run_id _,
      run_assoc, anchor_prod]
  let q := e.symm.trans (g.trans e)
  have c (a) : e (g a) = q (e a) := by simp [q]
  rw [toll_via he c]
  refine le_of_eq ((free_toll ..).mp (frozen (hx.gradeK _) q ?_))
  intro a
  obtain ⟨b,rfl⟩ := e.surjective a
  rw [← c]
  exact hg b

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift

namespace OAI.NumberTheory.Transcendence.PeriodBounds

theorem LowTestClaim.of_prerequisites [Arena.Facts] [DigitBand.CropFacts] : LowTestClaim := by
  intro _ A _ _ t ι _ B v hv j δ h Y _ p
  exact ThermalShift.melts (B.cut (fun _ => j)) hv h p

namespace ThermalShift
open Arena Hush Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.MixedTate.Interpolation DigitBand

variable {X Q K Y : Type}

/-! ## Gate tests on graded pieces -/

variable [Digit] {A : Arena} {t : Therm} {δ : ℝ}

theorem toll_Q [Arena.Facts] (e : X ≃ Q × K) (x : A X) (y : A Y) (p : Perm (Q × Y)) :
    toll (gradeQ e x ⊠ y) p ≤ toll (x ⊠ y) (sendQ e p) := by
  refine le_trans ?_ (dist_gradeQ (zipChart e (allQ Y)) ..)
  rw [gradeQ_run (zipChart e (allQ Y)) _ _ p (Equiv.refl _), gradeQ_zip, gradeQ_allQ]
  · exact le_rfl
  · intros; simp [sendQ]

theorem toll_K [Arena.Facts] (e : X ≃ Q × K) (x : A X) (y : A Y) (p : Perm (K × Y)) :
    toll (gradeK e x ⊠ y) p ≤ toll (x ⊠ y) (sendK e p) := by
  refine le_trans ?_ (dist_gradeK (zipChart e (allK Y)) ..)
  rw [gradeK_run (zipChart e (allK Y)) _ _ (Equiv.refl _) p, gradeK_zip, gradeK_allK]
  · exact le_rfl
  · intros; simp [sendK]

variable {ι : Type} {B L H : DigitBand ι} {x : A (Labels B)}

/-- Swap with a copy of the low digits. -/
def rinse (s : B.Parts L H) : Perm (Labels B × Labels L) :=
  sendQ s.split (prodComm ..)

theorem rinse_keep (s : B.Parts L H) (a) :
    (s.split (rinse s a).1).2 = (s.split a.1).2 := by
  simp [rinse, sendQ_apply]

/-- Shear reading off the high part. -/
def mistHigh (s : B.Parts L H) : Perm (Labels B × Labels H) :=
  shear (fun a => (s.split a).2)

/-- Both signed and plain swap, and cost-free reverse shear under upper cap.
(Cf. also D.ShearTest for the signed-swap identity idea; here on part of
the label, estimating literally the swap-action cost.) -/
theorem mist_swaps [Finite ι] (s : B.Parts L H) :
    ∃ r p q : Perm (Labels B × Labels H),
      (∀ l h z, r (s.split.symm (l,h),z) = (s.split.symm (l,h+z),z)) ∧
      (∀ l h z, p (s.split.symm (l,h),z) = (s.split.symm (l,z), -h)) ∧
      (∀ l h z, q (s.split.symm (l,h),z) = (s.split.symm (l,z), h)) ∧
      ∀ (u : ℝ) (x : A (Labels B)), Arena.Upper u x →
        let y := x ⊠ A.anchor (Labels H) u
        toll y r = 0 ∧
        toll y p ≤ toll y (mistHigh s).symm ∧
        toll y q ≤ toll y (mistHigh s).symm := by
  let f (z : Labels H) := -s.split.symm (0,z)
  let e := prodComm (Labels B) (Labels H)
  let r := e.trans ((shear f).trans e.symm)
  have eq (a b z) : r (s.split.symm (a,b), z) = (s.split.symm (a,b+z), z) := by
    change (s.split.symm (a,b) - -s.split.symm (0,z), z) = _
    rw [sub_neg_eq_add, s.good.add_symm]
  let p := (r.trans (mistHigh s)).trans r
  have signed (a b z) : p (s.split.symm (a,b), z) = (s.split.symm (a,z), -b) := by
    dsimp only [p]
    rw [trans_apply, trans_apply r (mistHigh s), eq,
        mistHigh, shear_apply]
    simp only [apply_symm_apply]
    rw [eq]
    simp
  let neg := (Equiv.refl (Labels B)).prodCongr (Equiv.neg (Labels H))
  refine ⟨r, p, p.trans neg, eq, signed, ?_, ?_⟩
  · intro a b z
    rw [trans_apply, signed]
    simp [neg]
  intro u x h y
  have cheap : toll y r = 0 := by
    have free : Free (A.anchor _ u ⊠ x) (shear f) := h f
    exact (free_toll ..).mp (free.via (run_swap ..) (fun _ => rfl))
  have toll_neg : toll y neg = 0 := by
    apply dist_eq_zero.mpr
    unfold y neg
    rw [Hush.run_prod, A.run_anchor]
    congr 1
    exact run_id _
  have cost : toll y p ≤ toll y (mistHigh s).symm := by
    refine (toll_trans ..).trans ?_
    rw [toll_symm, cheap, add_zero]
    exact (toll_trans ..).trans (by rw [cheap, zero_add])
  exact ⟨cheap, cost, (toll_trans ..).trans (by rw [toll_neg, add_zero]; exact cost)⟩

variable [Finite ι] [A.FlagInterpolation] [A.Fold] [DigitBand.CropFacts]

theorem rinse_low (s : B.Parts L H)
    (g : toll (x ⊠ A.anchor _ t.l) (rinse s) ≤ δ) : s.SplitsLow t x δ := by
  obtain ⟨y,hy⟩ := splitLow_swap (t:=t) s x (rinse s) (.refl _) (.refl _)
    (by intros; simp [rinse, sendQ_apply])
  exact ⟨y,hy.trans g⟩

theorem mist_high (s : B.Parts L H) (h : Upper t.u x)
    (g : toll (x ⊠ A.anchor _ t.u) (mistHigh s) ≤ δ) : s.SplitsHigh t x δ := by
  obtain ⟨_,_,q,_,_,swap,cost⟩ := mist_swaps (A := A) s
  obtain ⟨y,hy⟩ := splitHigh_swap (t:=t) s x q (.refl _) (.refl _) swap
  exact ⟨y,hy.trans ((cost t.u x h).2.2.trans (by rwa [toll_symm]))⟩

end ThermalShift

namespace ThermalShift

open Arena Hush Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit DigitBand

@[simp] theorem firstChart_apply {X : Type} [AddCommGroup X] (a : X × X) :
    firstChart X a = (a.1-a.2,a.1) := rfl

@[simp] theorem firstChart_symm_apply {X : Type} [AddCommGroup X] (a : X × X) :
    (firstChart X).symm a = (a.2,a.2-a.1) := rfl

variable [Digit] [Arena.Facts] {A : Arena} {X : Type} [AddCommGroup X]

theorem firstChart_eq {z : A (X × X)} {l u : ℝ} (h : Caps l u z) :
    gradeQ (firstChart X) z = gradeQ (diffChart X) z ∧
      gradeK (firstChart X) z = gradeK (diffChart X) z := by
  have he := GoodChart.diff (X := X)
  have ht : Triangular (firstChart X) (diffChart X)
      (Equiv.refl _).symm (Equiv.refl _).symm (Equiv.refl _).symm :=
    ⟨Neg.neg, fun a b => by simp [sub_eq_add_neg]⟩
  have rr (Z : Type) (x : A Z) : run (Equiv.refl _) x = x := run_id _
  constructor
  · simpa only [rr] using gradeQ_section he _ _ _ _ ht h
  · simpa only [rr] using gradeK_section he _ _ _ _ ht h

end ThermalShift
end OAI.NumberTheory.Transcendence.PeriodBounds

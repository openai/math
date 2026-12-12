module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Displacements
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Reading

/-!
# Cost of changes in observables

Conditional entropies bound the distance between two flows from the same
point, yielding cost estimates for permutations of auxiliary coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open CAT Circuit Microstates StateSpace Filter
open scoped NNReal Topology

section
variable {X Y Z W : Type}

section ReadFlow

variable [Alphabet X]

private lemma compare [Reading] {A : StateSpace} (x : A X) (s : ℝ≥0)
    {f : X → Y} {g : X → Z} (h : Refines f g) :
    dist ((A.readRay f).flow s x) ((A.readRay g).flow s x) ≤
      s * √(shannon f - shannon g) := by
  let r := A.readRay f
  let t := A.readRay g
  have i := entropy_refines_lip h (t.flow s x) (r.flow s x)
  simp only [StateSpace.Proof.entropy_eq_bus] at i
  change r.bus _ - t.bus _ ≤ r.bus _ - t.bus _ + _ at i
  rw [Ray.bus_flow, Ray.bus_flow, dist_comm] at i
  have e := r.evi s x (t.flow s x)
  have d := t.evi s x (r.flow s x)
  rw [Ray.dist_flow] at e d
  rw [dist_comm] at d
  change dist (r.flow s x) (t.flow s x) ≤ _
  rcases (dist_nonneg (x := r.flow s x) (y := t.flow s x)).eq_or_lt with z|z
  · rw [← z]; positivity
  · apply le_of_mul_le_mul_left _ z
    linear_combination e/2 + d/2 + (s:ℝ)*i

variable (d : Microstates)

def spanTime : ℝ≥0 := ⟨d.hi - d.lo, sub_nonneg.mpr d.ok⟩

def readFlow (f : X → Y) (x : d.A X) : d.A X :=
  (d.A.readRay f).flow (spanTime d) x

lemma readFlow_bound [Reading] (f : X → Y) (g : X → Z) (x : d.A X) :
    dist (readFlow d f x) (readFlow d g x) ≤
      spanTime d * √(shannon (fun x => (f x, g x)) - shannon f) +
      spanTime d * √(shannon (fun x => (f x, g x)) - shannon g) := by
  refine (dist_triangle _ (readFlow d (fun x => (f x, g x)) x) _).trans
    (add_le_add ?_ (compare x _ Refines.snd))
  rw [dist_comm]
  exact compare x _ Refines.fst

lemma readFlow_map [Alphabet Y] (e : X ≃ Y) (f : Y → Z) (x : d.A X) :
    readFlow d f (run e x) = run e (readFlow d (fun x => f (e x)) x) := by
  unfold readFlow
  rw [StateSpace.Proof.ray_run d.A e f, Ray.flow_map]

lemma readFlow_right [Alphabet Y] (f : Y → Z) (x : d.A X) (y : d.A Y) :
    readFlow d (fun p => f p.2) (x ⊠ y) = x ⊠ readFlow d f y := by
  unfold readFlow
  rw [StateSpace.Proof.ray_right, Ray.flow_pack, StateSpace.Proof.flow_const]

lemma readFlow_disp [Reading] (p : Equiv.Perm X) (f : X → Y)
    {x : d.A X} (hx : run p x = x) :
    dist (run p (readFlow d f x)) (readFlow d f x) ≤
      2 * (spanTime d * √(shannon (fun x => (f x, f (p x))) - shannon f)) := by
  have e : readFlow d f x = run p (readFlow d (fun x => f (p x)) x) := by
    rw [← readFlow_map, hx]
  rw [dist_comm]
  nth_rw 1 [e]
  rw [dist_run, dist_comm]
  refine (readFlow_bound d _ _ _).trans ?_
  rw [shannon_equiv, two_mul]

/-- OrthonormalRows state with a hot statistic. -/
def fresh (f : X → Y) : d.A X := readFlow d f (d.cold _)

lemma fresh_id : fresh d (id : X → X) = d.hot X := by
  unfold fresh readFlow cold hot
  rw [StateSpace.Proof.flow_id, shift_anchor]
  exact congrArg _ (show d.lo + (d.hi - d.lo) = d.hi by ring)

lemma fresh_const (c : Y) : fresh d (fun _ : X => c) = d.cold X := by
  unfold fresh readFlow
  rw [StateSpace.Proof.flow_const]

lemma fresh_pack [Alphabet Y] (f : X → Z) (g : Y → W) :
    fresh d (Prod.map f g) = fresh d f ⊠ fresh d g := by
  unfold fresh readFlow cold
  rw [anchor_prod, StateSpace.Proof.ray_prod, Ray.flow_pack]

lemma fresh_map [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    fresh d f = run e (fresh d (fun x => f (e x))) := by
  rw [fresh, fresh, ← readFlow_map, cold, cold, run_anchor]

lemma fresh_right [Alphabet Y] (f : Y → Z) :
    fresh d (fun p : X × Y => f p.2) = d.cold X ⊠ fresh d f := by
  rw [fresh, cold, anchor_prod, readFlow_right]
  rfl

lemma step_eq {ι : Type} [Finite ι] (n) :
    d.step ι n = fresh d (coarse n 0 ι) := by
  let e := ComplexDigits.chart n n rfl ι
  have h := fresh_map d e Prod.snd
  change fresh d (fun p => id p.2) = run e (fresh d (coarse n 0 ι)) at h
  rw [fresh_right, fresh_id] at h
  rw [step, splice, h]
  exact run_inv (X := d.A) e (fresh d _)

end ReadFlow

private lemma exists_key {p : Equiv.Perm (X × Y)} (hp : ∀ a, (p a).1 = a.1) :
    ∃ f, p = byKey f := by
  have hq (a) : (p.symm a).1 = a.1 := by rw [← hp, p.apply_symm_apply]
  let f (x : X) : Equiv.Perm Y := {
    toFun y := (p (x,y)).2
    invFun y := (p.symm (x,y)).2
    left_inv y := by
      dsimp only
      rw [show (x, (p (x,y)).2) = p (x,y) from Prod.ext (hp (x,y)).symm rfl, p.symm_apply_apply]
    right_inv y := by
      dsimp only
      rw [show (x, (p.symm (x,y)).2) = p.symm (x,y) from Prod.ext (hq (x,y)).symm rfl, p.apply_symm_apply]
  }
  exact ⟨f, Equiv.ext fun a => Prod.ext (hp a) rfl⟩

lemma aux_finite [Reading] (d : Microstates) [Alphabet X] [Alphabet Y]
    (p : Equiv.Perm (X × Y)) (hp : ∀ a, (p a).1 = a.1)
    (u : Y → Z) {x : d.A X} (hx : Lower d.lo x) :
    dist (run p (x ⊠ fresh d u)) (x ⊠ fresh d u) ≤
      2 * (spanTime d * √(
        shannon (fun a => (u a.2, u (p a).2)) - shannon (fun a : X × Y => u a.2))) := by
  rw [fresh, ← readFlow_right]
  refine readFlow_disp d _ _ ?_
  obtain ⟨f,rfl⟩ := exists_key hp
  exact hx f

private lemma sh_step {ι : Type} [Finite ι] (n) :
    shannon (coarse n 0 ι) = width (Deck ι n) / 2 := by
  rw [(fair_coarse (Nat.zero_le _)).shannon]
  unfold Deck Board
  rw [ComplexDigits.width_eq, ComplexDigits.width_eq, Nat.sub_zero, Nat.cast_add]
  ring

/-- A gate preserving "has delta" germwise acts with finite Step cost. -/
lemma step_near [Reading] (d : Microstates) {ι κ : Type} [Finite ι] [Finite κ]
    (p : ∀ n, Deck ι n ≃ Deck κ n)
    (h : ∀ᶠ x in germ (Deck ι), ∀ v, Delta x v →
      ∃ w, Delta (both (fun n => p n) x) w) :
    UL.Near Microstates.u (fun n => run (p n) (d.step ι n)) (d.step κ) := by
  let f n := coarse n 0 ι
  obtain ⟨C,hC⟩ := coarse_cost (fun n => p n) (fun _ => .equivalence _) f
    (h.mono fun _ h i => (delta_of_same 0 i).elim fun v => h v)
  use spanTime d * √C + spanTime d * √C
  filter_upwards [hC] with n hn
  let g := coarse n 0 κ
  rw [step_eq, step_eq, fresh_map d (p n) g, dist_run]
  have E : shannon (fun x => g (p n x)) = shannon (f n) := by
    rw [shannon_equiv, sh_step, sh_step]
    unfold width
    rw [Nat.card_congr (p n)]
  refine (readFlow_bound d (f n) _ _).trans ?_
  rw [E]
  have k := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (spanTime d).coe_nonneg
  exact add_le_add k k

end

/-! ## Cost API -/

variable {A : StateSpace} {X Y Z : ℕ → Type}

/-- Asymptotically free on these inputs. -/
def VanishingCost (x : ∀ n, A (X n)) (p : ∀ n, Equiv.Perm (X n)) : Prop :=
  Tendsto (fun n => dist (run (p n) (x n)) (x n)) gridFilter (𝓝 0)

namespace VanishingCost

variable {x : ∀ n, A (X n)} {p q : ∀ n, Equiv.Perm (X n)}

lemma of_fixed (h : ∀ᶠ n in gridFilter, run (p n) (x n) = x n) : VanishingCost x p :=
  (tendsto_const_nhds (x := (0:ℝ))).congr'
    (h.mono fun _ e => (dist_eq_zero.mpr e).symm)

lemma of_eq (h : VanishingCost x p) (e : ∀ n a, p n a = q n a) : VanishingCost x q :=
  (funext fun n => Equiv.ext (e n) : p = q) ▸ h

lemma trans (h : VanishingCost x p) (g : VanishingCost x q) : VanishingCost x (fun n => (p n).trans (q n)) := by
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using h.add g)
  intro n
  change dist (run ((show X n ⇝ X n from p n) ⨟ q n) (x n)) _ ≤ _
  rw [run_seq]
  exact (dist_triangle _ (run (q n) (x n)) _).trans_eq
    (congrArg (· + _) (dist_run _ _ _))

lemma symm (h : VanishingCost x p) : VanishingCost x (fun n => (p n).symm) := by
  refine h.congr (fun n => ?_)
  change _ = dist (run (invG (p n)) (x n)) (x n)
  rw [← dist_run (invG (show X n ⇝ X n from p n)) _ (x n), run_inv, dist_comm]

end VanishingCost

lemma vanishingCost_iff
    {x : ∀ n, A (X n)} {p : ∀ n, Equiv.Perm (X n)}
    {y : ∀ n, A (Y n)} {q : ∀ n, Equiv.Perm (Y n)}
    (e : ∀ n, X n ⇝ Y n) (he : ∀ n, run (e n) (x n) = y n)
    (hp : ∀ n a, e n (p n a) = q n (e n a)) :
    VanishingCost x p ↔ VanishingCost y q := by
  have h n : dist (run (p n) (x n)) (x n) = dist (run (q n) (y n)) (y n) := by
    have w : p n ⨟ e n = e n ⨟ q n := Equiv.ext (hp n)
    rw [← dist_run (e n), ← run_seq, w, run_seq, he]
  simp only [VanishingCost, h]

lemma vanishingCost_pack_iff (x : ∀ n, A (X n)) (y : ∀ n, A (Y n))
    (p : ∀ n, X n ⇝ X n) :
    VanishingCost (fun n => x n ⊠ y n) (fun n => p n ⨷ (idG : Y n ⇝ Y n)) ↔ VanishingCost x p := by
  have h n : dist (run (p n ⨷ idG) (x n ⊠ y n)) (x n ⊠ y n) =
      dist (run (p n) (x n)) (x n) := by
    rw [run_par, run_id, dist_pack_right]
  exact tendsto_congr h

lemma vanishingCost_extra_iff
    {x : ∀ n, A (X n)} {p : ∀ n, Equiv.Perm (X n)}
    {y : ∀ n, A (Y n)} {q : ∀ n, Equiv.Perm (Y n)}
    (z : ∀ n, A (Z n))
    (e : ∀ n, X n × Z n ⇝ Y n) (he : ∀ n, run (e n) (x n ⊠ z n) = y n)
    (hp : ∀ n a c, e n (p n a,c) = q n (e n (a,c))) :
    VanishingCost x p ↔ VanishingCost y q :=
  (vanishingCost_pack_iff x z p).symm.trans
    (vanishingCost_iff e he (fun n t => hp n t.1 t.2))

lemma vanishingCost_aux_base [Reading] {d : Microstates} [∀ n, Alphabet (X n)] [∀ n, Alphabet (Y n)]
    {x : ∀ n, d.A (X n)} (hx : ∀ᶠ n in gridFilter, Lower d.lo (x n))
    (u : ∀ n, Y n → Z n) (p : ∀ n, Equiv.Perm (X n × Y n)) (hp : ∀ n a, (p n a).1 = a.1)
    (safe : ∀ᶠ v in germ (fun n => X n × Y n),
      Same (both (fun n a => u n a.2) v) → Same (both (fun n a => u n (p n a).2) v)) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  have h := cost_of_germ (fun n (a : X n × Y n) => u n a.2) (fun n a => u n (p n a).2) safe
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hx.mono fun n => aux_finite d _ (hp n) _)
    (by simpa using (h.sqrt.const_mul (spanTime d : ℝ)).const_mul 2)

end OAI.NumberTheory.Transcendence.Schanuel.GridAction

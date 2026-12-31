module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Stride
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sweep

/-!
# Catching up on a firm grid
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube PIT Supply Sleeve Sweep Finset

variable {I : Type} {M : Machine I} {n d : ℕ}
variable {post : Post M} {Y : Fin n → I → Tokens} {P : Battery M}
variable {f : ∀ j, StepOp (Y j) P} {A : Vtx n → I → Tokens}
variable {m : I → Marker} {E : Battery M} {c : ℝ}

lemma Grid.window {U} {x} (h : Grid U post f A m x E c)
    {B} {e : Fin d ↪ Fin n} (he : Fresh B e) :
    Grid U post (fun j => f (e j)) (fun v => A (point (window B e v))) m
      (fun v => x (point (window B e v))) E c where
  slot _ := h.slot _
  paves := h.paves.mono fun i ok v t g => by
    have z := ok _ _ (he.edge g)
    rw [he.dir g] at z
    exact z
  diamond := h.diamond.mono fun i ok v t y z k g k' g' => by
    have a := ok _ _ _ _ (he.edge k) (he.edge g) (he.edge k') (he.edge g')
    simp only [strideBox] at a
    rw [he.dir k, he.dir g, he.dir k', he.dir g'] at a
    exact a

namespace Wage

variable [Serre.Available.{0}] {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {s : Station I} [s.U.CI] {w : Wage s.U p Z} {q : Spot w.recipe}
variable {x u : Qty} {b g : ℚ}

open scoped Ac

private def array {U : UFrame I} (w : Wage U p Z) (q : Spot w.recipe)
    (f : ∀ j, StepOp (Y j) P) (A : Vtx n → I → Tokens) (m : I → Marker)
    (X : Vtx n → Qty) (E : Battery M) (c : ℝ) (g : ℚ) (z : Z) :
    Sweep.Array (bowl U p).C (Fin n) where
  X B := (w.recipe.total z (X (point B)) (ticket (A (point B)) E P)).obj
  edge j _ _ := w.acts z _ _ (mealMap U p (strideEdge (f j) _ _ E))
  spot B := q.val z (A (point B)) m _ (stackCell E P) c (#B • g)
  spread k B := w.share z (X (point B)) (k • g) (ticket (A (point B)) E P)

variable {t : Station I} {r : Baton M}

lemma Sprint.rules (h : w.Sprint post q t u g d r)
    (seats : Seats s w) (real : post.Real s)
    (step : w.Stride u g) (start : w.pose x 0) (ng : 0 ≤ g)
    (grid : Grid s.U post f A m (rates x u) E c) (paid : r.Paid t u f)
    (z : Z) :
    (array w q f A m (rates x u) E c g z).Rules d := by
  have pose (B : Finset (Fin n)) (k) (le : k ≤ #B) :
      w.pose (rates x u (point B)) (k • g) := by
    have a := step.repeat_pose start (#B)
    rw [zero_add] at a
    rw [rates, point_level]
    exact seats.below a (nsmul_nonneg ng _) (nsmul_le_nsmul_left ng le)

  constructor
  · intro B
    dsimp [array]
    rw [zero_smul]
    exact seats.share_zero (pose B _ le_rfl) (real (grid.slot _)) z
  · intro B e he
    have sp : w.Spins u g (fun v => rates x u (point (window B e v)))
        (fun v => #(window B e v) • g) :=
      ⟨fun v => pose _ _ le_rfl, fun _ _ a => rates_edge _ _ (he.edge a),
       fun v t a => by rw [he.card, he.card, a.level, ← add_assoc, succ_nsmul]⟩
    exact (h.pays (paid.subtuple e) (grid.window he) sp).settles z (d+1)
  · intro B e he j hj v t a
    have sp : w.Spins u g (fun v => rates x u (point (window B e v)))
        (fun v => (j + level v) • g) :=
      ⟨fun v => pose _ _ (by rw [he.card]; omega), fun _ _ b => rates_edge _ _ (he.edge b),
       fun v t b => by rw [b.level, ← add_assoc, succ_nsmul]⟩
    have full v := seats.full (sp.pose v) (real ((grid.window he).slot v))
    have ed := (h.pays (paid.subtuple e) (grid.window he) sp).edges v t a
    exact (ed.accord (full _) (full _)).share z

variable {fee : Qty → ℚ → Z → ℝ}

lemma Sprint.catches (h : w.Sprint post q t u g d r)
    (seats : Seats s w) (real : post.Real s)
    (step : w.Stride u g) (start : w.pose x 0) (ng : 0 ≤ g)
    (o : w.Offer post q fee)
    (grid : Grid s.U post f A m (rates x u) E c) (paid : r.Paid t u f)
    (W : Finset (Fin n)) {e : Fin d ↪ Fin n} (bank : Sweep.Fresh W e)
    (hb : 0 ≤ b) (lag : b ≤ (#W - d) • g) (z : Z) :
    let batch := ticket (A (point W)) E P
    let x' := x + #W • u
    Swell M s x' batch (fun _ => x') m c ∧
    c * fee x' (#W • g) z ≤ rk (w.share z x' b batch) ∧
    rk (w.share z x' b batch) ≤ c * fee x' b z := by
  have spot : q.val z _ m (rates x u (point W)) _ _ _ ≤
      w.share z (rates x u (point W)) ((#W - d) • g) (ticket (A (point W)) E P) :=
     (h.rules seats real step start ng grid paid z).catches W bank
  have slot := grid.slot (point W)
  dsimp only
  rw [show rates x u (point W) = x + #W • u by rw [rates,point_level]] at slot spot
  have a := step.repeat_pose start (#W)
  rw [zero_add] at a
  have a' := seats.below a (nsmul_nonneg ng _) (nsmul_le_nsmul_left ng (Nat.sub_le _ d))
  have a'' := seats.below a' hb lag
  rw [← o.price a slot z, ← o.price a'' slot z]
  exact ⟨real slot, rk_mono (spot.trans (seats.share_le a' (real slot) hb lag z)),
    rk_mono (o.covers a'' slot z)⟩

public theorem Sprint.sandwich (h : w.Sprint post q t u g d r)
    (seats : Seats s w) (real : post.Real s)
    (reserve : post.Reserves s m)
    (step : w.Stride u g) (start : w.pose x 0) (ng : 0 ≤ g)
    (o : w.Offer post q fee)
    (stock : WellStocked t.U t.K t.F) (e : AddRoom t s)
    (supp : t.F.supports u) (nu : 0 ≤ u) (nc : 0 ≤ c)
    {k} (hb : 0 ≤ b) (lag : b ≤ (k - d) • g) (z : Z) :
    let y := x + k • u
    ∃ a, Swell M s y a (fun _ => y) m c ∧
      c * fee y (k • g) z ≤ rk (w.share z y b a) ∧
      rk (w.share z y b a) ≤ c * fee y b z := by
  have many : ManyRoles s.U (fun _ => Set.univ) :=
    ⟨0,.of_forall fun _ n => ⟨n,trivial,le_rfl,le_rfl⟩⟩
  obtain ⟨φ,-,v,f,-,p⟩ := e.flight h.stock stock supp nu (k+d) many Buffered.empty
  obtain ⟨_,_,book⟩ := reserve v f.1 (by rw [← e.eqU]; exact p.steps) (seats.white start) nc
  obtain ⟨W, j, sz, bank⟩ := bank_exists k d
  have a := h.catches seats real step start ng o book.grid p W bank hb
    (by rw [sz]; exact lag) z
  dsimp only at a
  rw [sz] at a
  exact ⟨_,a⟩


end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open PIT Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I}
variable [Serre.Available.{0}] {p : Lamps M} {Z : Type}

variable [GeneralizedBooleanAlgebra Z]
variable {s t : Station I} [s.U.CI] {w : Wage s.U p Z} {post : Post M} {q : Spot w.recipe}
variable {pitch : Qty → ℚ → Prop} {d : ℕ} {m : I → Marker}
variable {fee : Qty → ℚ → Z → ℝ}

/-- If a spot offers the invoice, sprint laws + margin
force actual spread earnings to attain it. Therefore by
`Offer.matches_of_charges` the spread itself equals the spot. -/
theorem SprintSupply.charges (h : w.SprintSupply post q t pitch d)
    (seats : Seats s w) (uniform : Uniform s w)
    (real : post.Real s) (reserve : post.Reserves s m)
    (runway : w.Runway t pitch) (ahead : w.HeadStart pitch d)
    (stock : WellStocked t.U t.K t.F) (e : AddRoom t s)
    (o : w.Offer post q fee) (smooth : w.Smooth fee) :
    w.Charges s fee := by
  intro x b a y m' c pose ha z
  have freq : ∃ᶠ b' in 𝓝 b, w.pose x b' ∧
      c * fee x b' z ≤ rk (w.share z x b a) ∧
      rk (w.share z x b a) ≤ c * fee x b z := by
    apply (ahead pose).mono
    rintro _ ⟨_,u,g,k,pitch,start,rfl,rfl,lag⟩
    obtain ⟨_, sprint⟩ := h u g pitch
    have step : w.Stride u g := runway.stride pitch
    obtain ⟨_,ha',lo,hi⟩ := sprint.sandwich seats real reserve step start
      (runway.rate pitch) o stock e (runway.support pitch) (runway.width pitch)
      (nonneg_cost ha) (seats.nonneg pose) lag z
    rw [uniform pose ha ha' z]
    exact ⟨by simpa using step.repeat_pose start k, lo, hi⟩
  refine le_antisymm freq.exists.choose_spec.2.2 ?_
  by_contra! gt
  have ev := ((smooth x z b pose).tendsto.const_mul c).eventually (lt_mem_nhds gt)
  rw [eventually_nhdsWithin_iff] at ev
  obtain ⟨_,⟨p,le,-⟩,a⟩ := (freq.and_eventually ev).exists
  exact le.not_gt (a p)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

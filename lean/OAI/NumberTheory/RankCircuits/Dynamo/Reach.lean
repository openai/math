module
public import OAI.NumberTheory.RankCircuits.Dynamo.Weights

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

abbrev Rule (α : Type*) := Weights → (Pin → α) → α → Prop

variable {α β : Type*} {S T : Space} [Law α S] [Law β T]
variable {r : Rule α} {x : α} {c : ℝˢ}

/-- Potential: legal observable on a collection of states A, satisfying
the step inequality whenever inputs and output are all in A. -/
structure Subharmonic (r : Rule α) (A : α → Prop)
    {g : Scale} (f : α → g.R) (ε : g.R) : Prop where
  legal : Legal (fun x : Subtype A => f x.val)
  nonneg : 0 ≤ ε
  step (w : Weights) (u : Pin → α) (v : α) : (∀ p, A (u p)) → A v → r w u v →
    f v ≤ w.E (fun p => f (u p)) + ε

/-- A closed control assertion for all states in A. -/
def Certificate (r : Rule α) (x : α) (c : ℝˢ) (A : α → Prop) :=
  ∀ {g : Scale}, g.Mod c → ∀ {f ε}, Subharmonic r A (g:=g) f ε →
    ∀ {y}, A y → f y ≤ f x + g.res c * ε

/-- Reachability from x with expected time cap c. -/
def Reach (r : Rule α) (x : α) (c : ℝˢ) (y : α) : Prop :=
  0 ≤ c ∧ ∃ A : α → Prop, A y ∧ Certificate r x c A

variable {g : Scale} {f : α → g.R} {ε : g.R}

theorem Subharmonic.pull {s : Rule β} {A : α → Prop} {B : β → Prop}
    (hf : Subharmonic r A f ε)
    (h : β → α)
    (l : Legal (fun x : Subtype B => h x.val))
    (m : ∀ x, B x → A (h x))
    (step : ∀ w u v, (∀ p, B (u p)) → B v → s w u v → r w (fun p => h (u p)) (h v)) :
    Subharmonic s B (fun x => f (h x)) ε where
  legal := by
    let h' (x : Subtype B) : Subtype A := ⟨h x.val, m x.val x.property⟩
    have lh' : Legal h' := by
      change Legal (fun x : Subtype B => (⟨h x.val,m _ x.property⟩ : Subtype A))
      -- use manual
      exact legal_fun fun _ _ hx => l.map hx
    exact legal_fun fun _ _ hx => hf.legal.map (lh'.map hx)
  nonneg := hf.nonneg
  step w u v hu hv hs :=
    hf.step w (fun p => h (u p)) (h v) (fun p => m _ (hu p)) (m _ hv) (step w u v hu hv hs)

theorem Subharmonic.restrict {A B : α → Prop} (h : Subharmonic r A f ε)
    (m : ∀ x, B x → A x) : Subharmonic r B f ε :=
  h.pull id (by unfold id; legal) m (fun _ _ _ _ _ => id)

namespace Reach
variable {y : α}

theorem nonneg (h : Reach r x c y) : 0 ≤ c := h.1

theorem bound (h : Reach r x c y) (m : g.Mod c)
    (sub : Subharmonic r (Reach r x c) f ε) :
    f y ≤ f x + g.res c * ε := by
  rcases h with ⟨p,A,hy,ha⟩
  exact ha m (sub.restrict (fun _ hz => ⟨p,A,hz,ha⟩)) hy

/-- Subharmonic induction principle with no error term. -/
theorem principle (h : Reach r x c y) (m : g.Mod c)
    (f : α → g.R) (l : Legal (fun x : Subtype (Reach r x c) => f x.val))
    (step : ∀ w u v, (∀ p, Reach r x c (u p)) → Reach r x c v → r w u v →
      f v ≤ w.E (fun p => f (u p))) :
    f y ≤ f x := by
  have s : Subharmonic r (Reach r x c) f 0 :=
    ⟨l, le_rfl, fun w u v a b d => by simpa using step w u v a b d⟩
  simpa using h.bound m s

theorem self (r : Rule α) (x : α) : Reach r x 0 x := by
  refine ⟨le_rfl, (· = x), rfl, ?_⟩
  intro _ _ f ε _ y hy
  subst y
  simp

theorem mono (h : Reach r x c y) {d} (e : c ≤ d) : Reach r x d y := by
  have p := h.nonneg
  refine ⟨p.trans e, Reach r x c, h, ?_⟩
  intro k m f ε hf z hz
  have : k.res c ≤ k.res d := by rtrop
  cash [hz.bound (by trop) hf, hf.nonneg]

/-- Transport a reachability result to an image. -/
theorem map (h : Reach r x c y) {s : Rule β} (f : α → β)
    (l : Legal (fun z : Subtype (Reach r x c) => f z.val))
    (step : ∀ w u v, (∀ p, Reach r x c (u p)) → Reach r x c v → r w u v →
      s w (fun p => f (u p)) (f v)) :
    Reach s (f x) c (f y) := by
  refine ⟨h.nonneg, (fun b => ∃ z, Reach r x c z ∧ b = f z), ⟨_,h,rfl⟩, ?_⟩
  intro k m F ε hF b hb
  obtain ⟨z,t,rfl⟩ := hb
  exact t.bound m (hF.pull f l (fun _ a => ⟨_,a,rfl⟩) step)

theorem weaken (h : Reach r x c y) {s : Rule α}
    (step : ∀ w u v, r w u v → s w u v) :
    Reach s x c y :=
  h.map (fun z => z) (by legal) (fun w u v _ _ => step w u v)

/-- Binary composition. -/
theorem trans {d z} (h : Reach r x c y) (j : Reach r y d z) :
    Reach r x (c+d) z := by
  refine ⟨add_nonneg h.nonneg j.nonneg,
    (fun a => Reach r x c a ∨ Reach r y d a), Or.inr j, ?_⟩
  intro k m F ε s a ha
  have p := h.nonneg
  have q := j.nonneg
  have t₁ {b} (b' : Reach r x c b) :=
    b'.bound (g:=k) (by trop) (s.restrict (fun _ => Or.inl))
  rw [Scale.res_add (by trop) (by trop)]
  cases ha with
  | inl a' => cash [t₁ a', s.nonneg, show 0 ≤ k.res d by rtrop]
  | inr a' =>
    cash [t₁ h, a'.bound (by trop) (s.restrict (fun _ => Or.inr))]

/-- Add a gate. -/
theorem gate {u : Pin → α} (h : ∀ p, Reach r x c (u p)) {w}
    (step : r w u y) :
    Reach r x (c+1) y := by
  have p := (h .a).nonneg
  refine ⟨by trop, (fun a => Reach r x c a ∨ a = y), Or.inr rfl, ?_⟩
  intro k m F ε s a ha
  rw [Scale.res_add (by trop) (by trop), Scale.res_one]
  have t {b} (b' : Reach r x c b) :=
    b'.bound (g:=k) (by trop) (s.restrict (fun _ => Or.inl))
  rcases ha with ha|rfl
  · cash [t ha, s.nonneg]
  apply (s.step w u a (fun i => .inl (h i)) (.inr rfl) step).trans
  focus_sum
  intro i
  cash [t (h i)]

end Reach
end OAI.NumberTheory.RankCircuits.Dynamo

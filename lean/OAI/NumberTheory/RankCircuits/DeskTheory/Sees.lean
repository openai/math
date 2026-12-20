module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Session

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

/-- World seen at an anchor by the run of sessions. -/
structure Sees [Finite Ω] [Nonempty Ω] (R : Arena C v.2)
    (x : Clock → Session S v Ω) (h : ℝ) (a : Ω → α) (w : World S v.1 α) : Prop where
  exposed : ∀ᶠ s in horizon, (x s).Open h a
  lim : Tendsto (fun s => (x s).signal R h a) horizon (𝓝 w.N)

namespace Sees

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Clock → Session S v Ω} {y : Clock → Session S v Ω'}
variable {R : Arena C v.2} {h k : ℝ} {a : Ω → α} {b : Ω' → β}
variable {w : World S v.1 α} {u : World S v.1 β}

lemma atWord (hx : Sees R x h a w) (z) :
    Tendsto (fun s => (x s).signal R h a z) horizon (𝓝 (w.N z)) :=
  tendsto_pi_nhds.mp hx.lim z

lemma exists_world [Finite α] (R : Arena C v.2) (light : Light x)
    (exp : ∀ᶠ s in horizon, (x s).Open h a) :
    ∃ w : World S v.1 α, Sees R x h a w := by
  obtain ⟨N,r,g⟩ := (light.map (fun z => z.signal R h a)).compact (R.compact α)
    (exp.mono fun _ t => t.realizable R)
  obtain ⟨M,z,e⟩ := r
  let w : World S v.1 α := ⟨M,z⟩
  exact ⟨w,exp,(show w.N = N from funext e).symm ▸ g⟩

lemma comp (hx : Sees R x h a w) (f : α → β) :
    Sees R x h (f ∘ a) (w.map f) where
  exposed := hx.exposed.mono fun _ t => t.comp f
  lim := by
    rw [tendsto_pi_nhds]
    intro z
    rw [World.N_map]
    simp only [← Session.signal_comp]
    exact hx.atWord _

lemma rest (hx : Sees R x h a w) :
    Sees R (fun s => x s.rest) h a w :=
  ⟨rest_tendsto.eventually hx.exposed,hx.lim.comp rest_tendsto⟩

lemma shift (hx : Sees R x h a w) {b : Ω' → α} {u}
    (hy : Sees R y k b u)
    {g : Ω' → Ω} {m : ℝ} (e : b = a ∘ g)
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s)) :
    w.Shift u (k-(h+m)) := by
  subst b
  intro F U i _ d hd z
  apply le_of_tendsto_of_tendsto (hy.atWord _) ((hx.atWord _).const_mul _)
  filter_upwards [hx.exposed, hy.exposed, grow] with s ox oy q
  exact ((ox.grows q oy.valid).transport R oy F U i d hd z).trans
    (mul_le_mul_of_nonneg_left (ox.grows_signal R q oy.valid _) (Real.exp_pos _).le)

private lemma toMap {p : Nat.Primes} (w : World S p α) (f : α → β) :
    w.Carries f (w.map f) id where
  zero F U _ _ z := by rw [World.proj_map]; exact id
  xi n F U _ _ z := by unfold World.Xi; rw [World.proj_map]; exact id

private lemma ofMap {p : Nat.Primes} (w : World S p α) (f : α → β) :
    (w.map f).Carries id w f where
  zero F U _ _ z := by rw [World.proj_map]; exact id
  xi n F U _ _ z := by unfold World.Xi; rw [World.proj_map]; exact id

variable [World.Rules S v.1]

lemma carries (hx : Sees R x h a w) (hy : Sees R y k b u)
    {g : Ω' → Ω} {m : ℝ}
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s))
    {X : Type} {f : α → X} {f' : β → X}
    (e : f' ∘ b = (f ∘ a) ∘ g) :
    w.Carries f u f' :=
  (toMap _ _).trans ((World.Rules.shift_carries
    ((hx.comp f).shift (hy.comp f') e grow)).trans (ofMap _ _))

/-- Expose a slower scale, so it can be fixed e.g. in a frame shift. -/
lemma carries_cons [Finite β] (hy : Sees R y k b u) (light : Light y)
    {X : Type} {f : α → X} {g : β → X}
    (step : ∀ t, ∀ u' : World S v.1 β, Sees R (fun s => y (Clock.cons t s)) k b u' →
      w.Carries f u' g) :
    w.Carries f u g := by
  apply World.Rules.carries_closed
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V,hV,cV,sub⟩ := exists_mem_nhds_isClosed_subset hU
  have ev : ∀ᶠ s in horizon, (y s).signal R k b ∈ V := hy.lim hV
  obtain ⟨t,j⟩ := (horizon_cons.mp (hy.exposed.and ev)).exists
  obtain ⟨u',hu'⟩ := exists_world R (light.partial_left t) (j.mono fun _ p => p.1)
  exact ⟨u'.N,sub (cV.mem_of_tendsto hu'.lim (j.mono fun _ p => p.2)), u',step t u' hu',rfl⟩

end Sees

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

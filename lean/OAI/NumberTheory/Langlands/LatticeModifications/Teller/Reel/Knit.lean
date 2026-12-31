module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # Stocking reels -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel

open PIT Pillar Supply Filter

variable {I D : Type} {M : Machine I} [AddCommGroup D] [Module ℚ D]

/-- Always has a leaf available. -/
def Knits (r : Reel M D) (s : Station I) (x : Qty) (a : D) : Prop :=
  ∀ t : ℚ, 0 < t → ∀ {Y}, Stack s (t • x) Y →
    ∀ᶠ i in s.U.f, ∃ v, r.leaf (t • x) (t • a) i (Y i) v

theorem Knits.stocks {r : Reel M D} {s : Station I} [s.U.CI] {x a} (h : r.Knits s x a)
    (n : ℕ) : (r.forge n x a).Stocks s (.any M) := by
  intro E hE
  have stock (k : ℕ) : ∀ᶠ i in s.U.f, ∀ A,
      Forge.Chip x none (s.K i) s.F (E i) k A →
      ∃ v, r.leaf (mesh k • x) (mesh k • a) i A v := by
    rw [s.U.eventually_forall]
    intro Y
    rw [Ultrafilter.eventually_imp]
    intro hy
    exact h _ (mesh_pos _)
      ⟨hE.mono (hy.mono fun _ b => b.inside), hy.mono fun _ b => b.steps rfl,
        hy.mono fun _ b => b.width⟩
  obtain ⟨m,hm,hm'⟩ := s.U.diagonal stock
  refine ⟨m,hm,fun k _ hk => ?_⟩
  filter_upwards [hk,hm'] with i hi hi'
  intro _ A hA
  obtain ⟨v,_,_,one,ok⟩ := hi' _ hi A hA
  exact ⟨v,one,trivial,ok⟩

variable {D' : Type} [AddCommGroup D'] [Module ℚ D']

/-- Two local reels print the same buttons on corresponding rays. -/
def Parallel (r : Reel M D) (r' : Reel M D') (x : Qty) (a : D) (a' : D') : Prop :=
  ∀ t : ℚ, 0 < t →
    r.pass (t • x) (t • a) = r'.pass (t • x) (t • a')

variable {r : Reel M D} {r' : Reel M D'} {x : Qty} {a : D} {a' : D'}

theorem Parallel.forge_eq (h : r.Parallel r' x a a') (n) :
    r.forge n x a = r'.forge n x a' := by
  have e (k) := h _ (mesh_pos k)
  simp only [forge, e]

theorem Parallel.symm (h : r.Parallel r' x a a') : r'.Parallel r x a' a :=
  fun t ht => (h t ht).symm

theorem Parallel.knits (h : r.Parallel r' x a a') {s} (g : r.Knits s x a) : r'.Knits s x a' := by
  intro t ht Y hY
  simpa only [leaf, h t ht] using g t ht hY

/-- One can always use the same menus along another ray
with the same nonzero width. -/
theorem Parallel.transfer (r : Reel M D) (hx : x ≠ 0) (a : D) (a' : D') :
    ∃ r', r.Parallel r' x a a' := by
  let f := Function.invFun (fun t : ℚ => t • x)
  refine ⟨⟨fun y _ => r.pass y (f y • a)⟩, fun t _ => ?_⟩
  change _ = r.pass _ (f (t • x) • a)
  have : f (t • x) = t := Function.leftInverse_invFun (smul_left_injective ℚ hx) t
  rw [this]

theorem Parallel.wheel (h : r.Parallel r' x a a') {t : ℚ} (ht : 0 < t)
    {i Y v} (w : r.Wheel (t • x) (t • a) i Y v) :
    r'.Wheel (t • x) (t • a') i Y v := by
  obtain ⟨n,tw⟩ := w
  refine ⟨n,Book.Twisted.mono tw ?_⟩
  have pos : 0 < (n : ℚ) := Nat.cast_pos.mpr (Book.Twisted.pos tw)
  intro A v
  simp only [smul_smul, leaf, h _ (mul_pos (inv_pos.mpr pos) ht), imp_self]

theorem Parallel.reliable (h : r.Parallel r' x a a') {s} {c : Award M D} {c' : Award M D'}
    (f : ∀ t : ℚ, 0 < t → ∀ {Y} (v : Button M Y),
      c.wins (t • x) (t • a) v → c'.wins (t • x) (t • a') v)
    (g : r.Reliable c s x a) : r'.Reliable c' s x a' :=
  fun t ht _Y hY v ev => f t ht v (g t ht hY v (ev.mono fun _ => h.symm.wheel ht))

open Wall

theorem Reliable.backs
    {R : Roster} {S : Wall.Shape R} {w : Wharf M} [w.st.U.CI] {Q : Counter S w.st.F}
    {r : Reel M Q.Yaw} {c : Award M Q.Yaw} {a}
    (h : r.Reliable c w.st x a) (lg : Q.ledger.Valid) (live : Q.ledger.live x a)
    {t : Teller M Q.Yaw} {n : ℕ}
    (sched : t.schedule = c.schedule w.st Q.ledger n) (o) :
    (r.forge n x a).Backs (rate x a) (t.edict w Q o) := by
  refine ⟨⟨lg.live_nonneg live, lg.live_supports live,
    one_smul _ _, funext fun _ => one_smul _ _⟩, fun A hA => ?_⟩
  obtain ⟨m,hm,win⟩ := (h.forecast lg live sched).honors A hA
  refine ⟨m,hm,fun k kg kb t ht q hq => ?_⟩
  exact (motion_iff ..).mpr (.inr (.inl (win k kg kb t ht q hq)))

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel

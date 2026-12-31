module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Cylinder
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Story
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Routing
public import OAI.NumberTheory.Langlands.EN.Patchbay.Head
public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.Fall

/-!
# Horizontal story

The vision includes the many macro pictures, one per choice of
volume (energy unit). In each one we can interpret endomorphisms
of the page as rays by using the head. We assemble the rays at
different widths and layouts through the given routing.

No soundness needed of routing for this first set of laws. Even
without full coverage, the rendering operation has a fallback for
the uncovered part.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open EN Sight
open BTProb Patchbay

variable [Env] {r : Run}

omit [Env] in
scoped instance : r.scale.family.U.CI :=
  inferInstanceAs UFrame.omega.CI

namespace Run

abbrev Patrol (r : Run) :=
  ∀ i, Cabinet (r.Page i) r.P.p (r.divisor i)⁻¹

namespace Patrol
variable (A : Patrol r)

abbrev passive := windows UFrame.omega (fun i => (A i).X)

@[implicit_reducible]
def spring (W) : r.Spring W where
  geo i := (A i).G
  rates i X := by
    rw [(A i).rate, div_eq_inv_mul]
    rfl
  chip i := (A i).chip _

abbrev lab (r : Run) (i : ℕ) := Lab.ofFinite (r.Page i)
abbrev port (i) := (A i).G.socket.cell (r.Page i)
abbrev poles (i) := (A i).G.socket.poles ((A i).G.socket.wireFor (r.Page i))

structure Beam (i : ℕ) where
  state : ℝ → State (A i).G (lab r i)
  ray : IsBTRay 0 (fun t => (A i).screen.view (state t))

namespace Beam
variable {A} {i : ℕ} (x : A.Beam i)

def flag (w : PosReal) : Score2 ((A i).sys.win w) :=
  rayFlag 0 w (fun t => (A i).screen.view (x.state t))

theorem rect (sm : SmoothingAPI.{0}) (t) :
    (A i).sys.Rect (fun w => (x.flag w).ge t) :=
  fun _ _ _ h => sm.layer_rayFlag h x.ray t

/-- A beam from the range rays of an operator. -/
def ofOp (a : Polarity) (f : Mor (A.port i) (A.port i)) (h : VReg f) : A.Beam i where
  state := (A.poles i).pt a f
  ray := ((A i).G.socket.poles_view _ ((A i).solid.to_guard)).isBTRay a h

end Beam
end Patrol
end Run

namespace Bay
variable (b : Bay r) (A : r.Patrol)

structure Vision where
  path : b.B.Path
  t (u : ℕ → PosReal) : (A.spring b.W₁).Tank u
  head (u) : (t u).patchbay.Head (t u).Y u (fun i => (A i).screen)

namespace Vision

open Langlands

variable {b A} (v : b.Vision A) (s : b.Routing A.passive)

theorem of_tanks [BTProb.HasLimits] [Screen.LimitTheory] (sm : SmoothingAPI.{0})
    (ht : ∀ u, Nonempty ((A.spring b.W₁).Tank u)) :
    Nonempty (b.Vision A) := by
  let tanks u := (ht u).some
  refine ⟨⟨Classical.ofNonempty, tanks, fun u => Classical.choice ?_⟩⟩
  exact Head.nonempty sm (unitScale.D u) (fun i => (A i).solid.to_guard)

abbrev eyes (k : Spool) := v.head k.u

variable [SortTheorem] [UltraResults] [CutRepAPI] [PatchTheorem] [PigmentTheorem]

@[reducible] def story : b.Story where
  vol u := {
    R := (v.t u).R b.Mark
    binder := (v.t u).binder b.Mark v.path
    book L θ := ((v.head u).render (.mul L) (s.patch θ)).precomp ((v.t u).act b.Mark) }
  complete _ := CutRepAPI.complete _
  fall phase := b.S.fall (b.major phase)

abbrev page (k : Spool) := v.t k.u
abbrev text (k : Spool) := (v.page k).Tile b.Mark

/-- Flag tuple on the passive slab seen by the chart. -/
def sees (k : Spool) (a : Polarity) (f : v.text k) (p : b.B.Path) :
    (A.passive.win k.width).Flags :=
  ((v.eyes k).book (.mul k.L)).pt a ((v.page k).watch b.Mark p f)

variable (k : Spool) (θ : r.Ship)

theorem pt (a) (f : v.text k) :
    ((v.story s).book k θ).pt a f =
      ((v.eyes k).render (.mul k.L) (s.patch θ)).pt a ((v.page k).act b.Mark f) := by
  cases a <;> rfl

theorem read (a) (f : v.text k) :
    ((v.story s).book k θ).pt a f = (s.patch θ).render _ (v.sees k a f) := by
  rw [pt]
  exact (v.eyes k).render_pt _ _ _ _

theorem plain (a) (f : v.text k) (hf : Plain ((v.story s).post k).proj f) :
    ((v.story s).book k θ).pt a f =
      s.L.plain.copyFlag k.width (v.sees k a f v.path) := by
  rw [pt]
  exact (v.eyes k).render_plain _ _ _ ((v.page k).watch_plain b.Mark v.path f hf)

theorem plain_rk (f : v.text k) (hf : Plain ((v.story s).post k).proj f) :
    ((v.story s).book k θ).rk f =
      (v.page k).patchbay.cost v.path ((v.page k).act b.Mark f) :=
  (v.eyes k).render_plain_rk _ _ ((v.page k).watch_plain b.Mark v.path f hf)

theorem level (a) (f : v.text k) (hf : VReg f) :
    pairing (b.sky k) (((v.story s).book k θ).pt a f) = 0 := by
  rw [pt]
  exact (v.eyes k).vertical_render _ _ _ (hf.map _)

theorem regular : ((v.story s).studio k).Regular where
  norm θ i := by
    change ((v.story s).book k θ).rk _ = _
    rw [v.plain_rk s k θ]
    · exact (v.page k).cost_one b.Mark v.path i
    · simp [Plain]
  suffix_rk θ i := by
    change ((v.story s).book k θ).rk _ = _
    rw [v.plain_rk s k θ]
    · exact (v.page k).cost_hi b.Mark v.path i
    · change Plain _ (Matrix.single i i (((v.story s).post k).hi ..))
      simp [Plain, Postal.proj_hi]
  agree θ θ' := {
    pos hf _ := (v.plain s k θ .pos _ hf).trans (v.plain s k θ' .pos _ hf).symm
    neg hf _ := (v.plain s k θ .neg _ hf).trans (v.plain s k θ' .neg _ hf).symm
  }

theorem sound : (v.story s).Sound where
  regular := v.regular s
  level k θ _ h := ⟨v.level s k θ .pos _ h.vreg, v.level s k θ .neg _ h.vreg⟩
  radius phase := (b.S.contraction_fall (b.major phase)).radius_le
  test_le _ := b.S.test_le_pairing_fall _


/-! ## Paying readings with beams -/

abbrev Train (b : Bay r) (A : r.Patrol) := ∀ i, b.Mark i → A.Beam i

def Paid (a : Polarity) (f : v.text k) (x : Train b A) : Prop :=
  ∀ p, (A.passive.win k.width).Rep
    (fun i => (x i (p i)).flag (k.width i)) (v.sees k a f p)

omit [PigmentTheorem] in
theorem pay (a) (f : v.text k) (hf : VReg f) (x : Train b A)
    (h : ∀ p t, 0 ≤ t →
      (v.page k).L.Rep (A := (v.page k).Y.rep.obj.lab) (fun i => (x i (p i)).state (t * (k.u i).val))
        (((v.page k).patchbay.S.poles (v.page k).Y.tgt).pt a
          ((v.page k).watch b.Mark p f) t)) :
    v.Paid k a f x :=
  fun p => (v.eyes k).rep (.mul k.L) a (hf.map ((v.page k).watch b.Mark p))
    (fun i => (x i (p i)).state) (.of_forall fun _ => (x _ _).ray) (h p)

abbrev Roll (b : Bay r) (A : r.Patrol) := ∀ i, b.Mark i → Mor (A.port i) (A.port i)

omit [PigmentTheorem] in
theorem pay_load (a) (f : v.text k) (hf : VReg f) (x : Train b A)
    (g : Roll b A)
    (hx : ∀ i m t, 0 ≤ t → (x i m).state t = (A.poles i).pt a (g i m) t)
    (hf' : (v.page k).act b.Mark f = (v.page k).patchbay.loadEnd b.Mark (v.page k).Y g) :
    v.Paid k a f x := by
  apply pay _ _ _ _ hf
  intro p t ht
  have eq (i m) := hx i m (t * (k.u i).val) (mul_nonneg ht (k.u i).2.le)
  simp only [eq]
  have e : (v.page k).watch b.Mark p f =
      (v.page k).patchbay.lift (v.page k).Y (v.page k).Y (fun i => g i (p i)) := by
    change ((v.page k).patchbay.path b.Mark p).map ((v.page k).act b.Mark f) = _
    rw [hf', Patchbay.loadEnd_apply, Patchbay.path_load]
  rw [e]
  exact (v.page k).patchbay.rep_poles (v.page k).Y (fun i => g i (p i)) a t

/-- A paid train witnesses the reading by passive micro flags. -/
theorem witness (hs : s.Sound) (hr : b.Resident k.width θ)
    {a f x} (hp : v.Paid k a f x) :
    ∃ z : b.B.Path → (A.passive.win k.width).Flags,
      ((v.story s).book k θ).pt a f =
        (s.patch θ).assembleFlag _ ((A.passive.win k.width).roll b.B z) ∧
      ∀ p, (A.passive.win k.width).Rep (fun i => (x i (p i)).flag (k.width i)) (z p) := by
  refine ⟨_, ?_, hp⟩
  rw [v.read s, (s.patch θ).render_eq (hs.patch hr)]

end Vision
end Bay
end OAI.NumberTheory.Langlands.WeightMonodromy.Period

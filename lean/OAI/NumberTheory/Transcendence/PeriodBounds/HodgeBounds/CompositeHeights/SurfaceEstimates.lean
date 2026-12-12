module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Accounts
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open CompositeHeights VolumeComparison Puiseux
open scoped Alphabet

/-! ## Depth -/

section
variable {R X : Type} [CommRing R] [Fintype X] [DecidableEq X]
  {P : Leaves R}

private lemma knot_song {n : ℕ} (s : EvaluationDiagram (Matrix X X R) n) (rev)
    (up : ∀ i, P (s.up i)) (down : ∀ i, P (s.down i))
    (hit : Knot P 0 (s.hit rev)) :
    Knot P (2*n) (s.play rev) := by
  have := s.play_induct rev (fun i y => Knot P (2*(n-i.val)) y)
    (hit.mono (Nat.zero_le _)) (by
      intro i y ih
      exact ((Knot.mul (.seed (down i)) ih).mul (.seed (up i))).mono (by simp; omega))
  simpa using this

private lemma knot_loop {I : Type} [Fintype I] (o : FullOrder I) {len : I → ℕ}
    (s : ∀ i, EvaluationDiagram (Matrix X X R) (len i)) (rev)
    (up : ∀ i j, P ((s i).up j)) (down : ∀ i j, P ((s i).down j))
    (hit : ∀ i, Knot P 0 ((s i).hit rev)) :
    Knot P (∑ i, (2*len i+1)) (tune o s rev) := by
  apply tuneInduct o s rev (fun i => 2*len i+1) (fun d x => Knot P d x) Knot.one
  intro i d x hx
  rw [add_right_comm]
  exact ((knot_song (s i) rev (up i) (down i) (hit i)).mono (Nat.le_add_right ..)).mul
    (hx.mono (Nat.le_add_left ..))

end

variable [Digit] {V : Chapel} {I ι : Type} {a : Hour V I} {t : Tent V}

public lemma RouteSelection.Has.inside {g : RouteSelection V} {j x} (h : g.Has j x) : inside g.vertices j x := by
  cases x
  · trivial
  · exact h _ rfl

private lemma beats_le {b : TestBlocks V} (hinj : Function.Injective b.key) (g : RouteSelection V) :
    (∑ x : Sigma b.rank, (2*g.len (b.key x.1) x.2 + 1)) + 8 ≤ g.beats := by
  classical
  let w (j : V.J) := ∑ i, (2*g.len j i+1)
  simp only [Fintype.sum_sigma, RouteSelection.beats, add_le_add_iff_right]
  change ∑ j, w (b.key j) ≤ ∑ j, w j
  rw [← Finset.sum_image hinj.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private def rawTip {b : TestBlocks V} {L : WindingLayout b a} {e j x} (n : L.InitialConstraint e j x) :
    Reed V.sheet (b.f j).C (x.getD 0) a.b (L.F j) (atArc (a.u (b.key j)) x) e where
  π := n.π
  base := n.base
  line := by cases x <;> exact n.line

variable {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}

namespace ArithmeticGates

variable (q : ArithmeticGates t l) (j : J) (L : ι → ℕ) (v : ι) (d : ℕ)

public lemma node (r c x y) :
    Jet.Nodes V.sheet t.g.vertices q.podium t.normalize d ((1+t.C)*d)
      ((q.loopData j).rig.score.step (q.loopData j).kits t.normalize t.C L v d r c x y) := by
  have hx := t.g.has_node _ c x
  have hy := t.g.has_node _ c y
  exact Jet.Nodes.step (a := q.podium) (d := d) (l := t.C*d)
    ⟨j,r⟩ ((l j).rep L v r) le_rfl (by simp [add_mul]) hx.inside hy.inside
    (rawTip ((q.loopData j).rig.startsAt r _ hx)) (rawTip ((q.loopData j).rig.startsAt r _ hy))

public lemma splice (hinj : Function.Injective (b j).key)
    (L : ι → ℕ) (v : ι) (d : ℕ) :
    Splice (Jet.Nodes V.sheet t.g.vertices q.podium t.normalize d ((1+t.C)*d))
      t.g.beats ((q.loopData j).u L v d) := by
  refine Splice.mono (splice_double ?_ ?_) (beats_le hinj t.g)
  all_goals
    exact knot_loop _ _ _ (fun _ _ => node ..) (fun _ _ => node ..) (fun _ => .perm _)

public lemma splice_steps (hinj : Function.Injective (b j).key)
    (L : ι → ℕ) (v : ι) (d : ℕ) :
    Splice (q.podium.Steps V.sheet t.g.vertices ((1+t.C)*d))
      t.g.beats ((q.loopData j).u L v d) :=
  Jet.splice_imp (q.splice j hinj L v d) Jet.Nodes.steps

end ArithmeticGates

/-! ## Analysis at a seat -/

open Filter _root_.Topology Real

public lemma Tent.Audible.nhds {e s z} (h : t.Audible e s z) :
    ∀ᶠ y : ℂ × ℂ in 𝓝 (s,z), t.Audible e y.1 y.2 := by
  filter_upwards [
    continuousAt_fst.norm.eventually (gt_mem_nhds h.small),
    continuousAt_snd.eventually_ne h.nz,
    (continuousAt_snd.norm.pow ..).eventually (gt_mem_nhds h.low)]
    with y hs nz hz
  exact ⟨hs,nz,hz⟩

omit [Digit] in
public lemma differentiable_fuse : Differentiable ℂ (fun y : ℂ × ℂ => fuse y.1 y.2) :=
  differentiable_pi.mpr (by rintro (_|_); exact differentiable_snd; exact differentiable_fst)

/-! ## Per slot -/

variable {k budget : ℝ} {D N : ℕ} {fixed : FixedList} {e : ℕ+}

private lemma uses {b : TestBlocks V} {L : WindingLayout b a} (hl : (L.K.len : ℝ) ≤ D * Real.log k) :
    usesLevel (bandLimit k D) L.bar :=
  ⟨le_max_left .., max_le_max le_rfl (Nat.le_floor hl)⟩

public lemma Lineup.ok (hl : Lineup k D l) (q : ArithmeticGates t l) :
    q.roster.Ok (bandLimit k D) :=
  fun x => uses (hl.band x.1)

namespace Accounts

variable (h : Accounts t a k D N budget fixed)

section
variable {b : TestBlocks V} {L : WindingLayout b a}

private def stub (L : WindingLayout b a) : Roster V where
  X := b.B
  j := b.key
  l _ := L.bar
  kit _ := { I := Unit, mark := (), F := fun _ _ => [], F' := fun _ _ => [] }

include h

public lemma startsAt (he : e = bandRoot V k D) (hl : (L.K.len : ℝ) ≤ D * Real.log k)
    (j) {x} (hx : t.g.Has (b.key j) x) :
    Nonempty (L.InitialConstraint e j x) ∧ ∀ n : L.InitialConstraint e j x, n.Upper := by
  obtain ⟨_, m⟩ := h
  obtain ⟨_, pay⟩ := m.pay (stub L) (fun _ => uses hl) e he
  cases x <;> exact pay.reeds j hx.inside

public lemma hears (he : e = bandRoot V k D) (hl : (L.K.len : ℝ) ≤ D * Real.log k)
    {i : I} {p : a.Choice i} (hp : a.TunedIn p t.g) : L.Hears t p e := by
  obtain ⟨_, m⟩ := h
  obtain ⟨_, pay⟩ := m.pay (stub L) (fun _ => uses hl) e he
  have w : a.watched t.g p.σ := ⟨i,p,hp,rfl⟩
  have ok {s z} (u : t.Audible e s z) :=
    pay.bloom w (u.small.trans_le m.radius) u.nz u.low
  constructor
  · intro j x n hx s z u
    exact (ok u).safe j (rawTip n) hx.inside
  · intro j x n hx s z u f
    exact ((ok u).diff j (rawTip n) hx.inside f).continuousAt.comp
      (f := fun y : ℂ × ℂ => fuse y.1 y.2)
      (differentiable_fuse (s,z)).continuousAt

end

include h

public lemma surface (norm : t.normalize = true)
    (hl : Lineup k D l) (q : ArithmeticGates t l) (he : q.e = bandRoot V k D)
    (ready : ∀ j, (l j).Ready (q.loopData j).kits t.normalize)
    {i : I} {p : a.Choice i} (hp : a.TunedIn p t.g)
    {S : Bool → ℝ} (hs : exp (-S true) < t.rs) (hz : exp (-S false) < t.rw) :
    Jet.Surface V.sheet t.g.vertices q.podium t.g.beats p.σ S := by
  obtain ⟨R, m⟩ := h
  obtain ⟨st, pay⟩ := m.pay q.roster (hl.ok q) _ he
  rw [norm] at ready
  refine ⟨fun x => ready x.1 x.2, R.H, st.H, ?_⟩
  intro θ
  -- Compare surface_of_yield
  let x := tint (mesh q.e) S θ
  have aud : t.Audible q.e (x true) (x false) := by
    refine ⟨?_, norm_pos_iff.mp (by simp [x, norm_tint]),
      (Jet.norm_tint_pow _ _ _ _).trans_lt hz⟩
    rw [← Jet.norm_tint_pow (mesh q.e) S θ true] at hs
    simpa [x, mesh, fuse] using hs
  have pair := (continuous_apply (A := fun _ => ℂ) true).prodMk (continuous_apply false)
  filter_upwards [(pair.tendsto x).eventually aud.nhds] with y u
  exact pay.bloom ⟨i,p,hp,rfl⟩ (u.small.trans_le m.radius) u.nz u.low

end Accounts

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wave
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Exact formulas for a finite presentation

`Stage.Valid.tile_input` gives the input canvas. Its signal factor carries exactly
the `glow` of the physical sum, plus cold. With full box both auxiliaries
have upper caps. If the message is uniform modulo periods, we can swap
catalyst with a fresh cold letter by an exact message permutation, giving
zero catalyst entropy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Canvas Lab

variable {ι B : Type} [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}

namespace Box

variable (b : Box ι)

/-- Tagged version of the noise point. -/
def node (σ : V ι) (n : b.Noise) : G ι B := (b.point σ n, 0)

lemma node_mem (σ : V ι) (n) : b.node σ n ∈ grid (b.mesh σ) B :=
  mem_grid_iff.mpr (b.point_mem σ n)

lemma supports_pull {N : Lab finiteKit} {u : Option (Smooth ι M)}
    (h : b.Supports u) (f : N → M) :
    b.Supports (pullSmooth f u) := by
  intro _ hs
  obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact h _ hu

end Box

namespace Stage

abbrev ground (s : Stage ι B) (m : Msg ι B M) := grid (s.b.mesh m.σ) B

abbrev label [Finite ι] (s : Stage ι B) (M : Lab finiteKit) :=
  (s.a.C.lab.prod s.b.noise.lab).prod M

def msgVal (s : Stage ι B) (m : Msg ι B M) (v : M) := s.a.q (m.m v)

def nodeVal (s : Stage ι B) (σ : V ι) (n) := s.a.q (s.b.node σ n)

namespace Valid

variable {s : Stage ι B} {m : Msg ι B M} {J : Mark ι B D}
  {T : ℝ} {x : State H D.lab} {I : Type*} (hs : s.Valid m J)
include hs

lemma pull {N : Lab finiteKit} (f : N → M) : s.Valid (m.pull f) J :=
  ⟨hs.covers, s.b.supports_pull hs.supports f, fun v => hs.mem (f v)⟩

lemma pad (P : Lab finiteKit) (f : P → G ι B) (hf : ∀ p, f p ∈ s.ground m) :
    s.Valid (m.pad P f) J :=
  ⟨hs.covers, (hs.pull (N := M.prod P) Prod.fst).supports,
    fun _ => (s.ground m).add_mem (hs.mem _) (hf _)⟩

lemma node_eq (full : s.Full m.σ) {n} {y : V ι} (hm : y ∈ net (s.b.mesh m.σ))
    (h : Cong (net (s.b.side m.σ)) (s.b.point m.σ n) y) :
    s.nodeVal m.σ n = s.a.q (y, 0) := by
  rw [nodeVal, ← sub_eq_zero, ← hs.covers.sub (s.b.node_mem _ _) (mem_grid_iff.mpr hm)]
  exact full _ (mem_grid_iff.mpr h.mem) (sub_self _)

lemma node_add (full : s.Full m.σ) (n n') :
    s.nodeVal m.σ (n + n') = s.nodeVal m.σ n + s.nodeVal m.σ n' := by
  rw [hs.node_eq full ((net _).add_mem (s.b.point_mem _ _) (s.b.point_mem _ _))
    (s.b.point_add ..)]
  unfold nodeVal
  rw [← hs.covers.add _ (s.b.node_mem _ _) _ (s.b.node_mem _ _)]
  exact congrArg s.a.q (Prod.ext rfl (zero_add _).symm)

variable [Fintype ι]

lemma tile_input (c : I → s.a.C) (n : I → s.b.Noise) (v : I → M) :
    tile (fun i => ((c i, n i), v i)) (s.input m J T x) =
      tile (fun i => c i + s.msgVal m (v i) + s.nodeVal m.σ (n i)) (s.a.signal J T x) *
      tile (fun i => (n i, v i)) (s.b.state H m.smooth T) := by
  rw [input, tile_push, tile_tens]
  congr 2
  funext i
  rw [add_assoc, msgVal, nodeVal, ← hs.covers.add _ (hs.mem _) _ (s.b.node_mem _ _)]
  rfl

lemma input_pull {N : Lab finiteKit} (e : Gate N M) :
    s.input (m.pull e) J T x =
      push ((Gate.refl _).prod e.symm) (s.input m J T x) := by
  rw [← tile_id_eq, tile_push]
  erw [(hs.pull e).tile_input (fun i : s.label N => i.1.1) (fun i => i.1.2) Prod.snd,
    hs.tile_input (fun i : s.label N => i.1.1) (fun i => i.1.2) (fun i => e i.2)]
  have hp := s.b.pull_W H m.smooth T e 0
  rw [Box.W_zero, Box.W_zero] at hp
  erw [hp, tile_push]
  rfl

lemma tile_pad (P : Lab finiteKit) (f : P → G ι B) (hf : ∀ p, f p ∈ s.ground m)
    (c : I → s.a.C) (n : I → s.b.Noise) (v : I → M) (p : I → P) :
    tile (fun i => ((c i, n i), v i, p i)) (s.input (m.pad P f) J T x) =
      tile (fun i => ((c i + s.a.q (f (p i)), n i), v i)) (s.input m J T x) *
      tile p (0 : State H P) := by
  have hp := s.b.pull_tile_W_pad H m.smooth T (.refl (M.prod P)) 0 n
    (fun i => (v i, p i))
  rw [Box.W_zero, Box.W_zero] at hp
  rw [(hs.pad P f hf).tile_input, hs.tile_input]
  erw [hp, ← mul_assoc]
  congr 3
  funext i
  change c i + s.a.q (m.m (v i) + f (p i)) + s.nodeVal m.σ (n i) =
    c i + s.a.q (f (p i)) + s.a.q (m.m (v i)) + _
  rw [hs.covers.add _ (hs.mem _) _ (hf _)]
  abel


variable [Split H] [Control H] (hv : J.Valid) (cap : Caps D x 0 T)
include hv cap

lemma low : LowAll (s.input m J T x) 0 :=
  ((hs.covers.caps_signal hv cap).lowAll.tens (s.b.low_state _ _ _ cap.le)).push _

omit [Split H] in
lemma catalyst : High (catShift s.a.C _ _) (s.input m J T x) T := by
  refine ((hs.covers.caps_signal hv cap).high.onFst _).push _ _ (fun i d => ?_)
  exact Prod.ext (Prod.ext (add_sub_right_comm ..) rfl) rfl

lemma noise (full : s.Full m.σ) :
    High (((Shift.reg s.b.noise).onSnd s.a.C.lab).onFst M) (s.input m J T x) T := by
  let I := s.b.noise.lab.prod (s.label M)
  let n (i : I) := i.2.1.2
  let n' (i : I) := n i + i.1
  let c (i : I) := i.2.1.1
  let v (i : I) := i.2.2
  rw [High, ← tile_iff_push, tile_tens, tile_tens]
  erw [hs.tile_input c n v, hs.tile_input c n' v]
  have h (i) : (c i + s.msgVal m (v i) + s.nodeVal m.σ (n i)) + s.nodeVal m.σ i.1 =
      c i + s.msgVal m (v i) + s.nodeVal m.σ (n' i) := by
    rw [add_assoc, ← hs.node_add full]
  erw [← mul_assoc, (hs.covers.caps_signal hv cap).high.tile_shift
      (fun i : I => i.1) (b := fun i => c i + s.msgVal m (v i) + s.nodeVal m.σ (n i))
      ⟨s.nodeVal m.σ, True.intro⟩ h]
  have k := (s.b.high_state H m.smooth T).tile_shift (fun i : I => i.1)
    (b := fun i => (n i, v i)) (b' := fun i => (n' i, v i)) (.id _) (fun _ => rfl)
  rw [mul_right_comm]
  erw [k]
  rw [mul_right_comm, mul_assoc]
  rfl

lemma ready (full : s.Full m.σ) : Ready s.a.C s.b.noise T (s.input m J T x) :=
  ⟨cap.le, hs.low hv cap, hs.catalyst hv cap, hs.noise hv cap full⟩

omit [Split H] in
lemma fills (p : I → G ι B) (hp : ∀ i, p i ∈ s.ground m)
    (n : I → s.b.Noise) (v : I → M) :
    Fills (tile (fun i => ((s.a.q (p i), n i), v i)) (s.input m J T x))
      (glow (s.ground m) J T x (fun i => p i + m.m (v i) + s.b.node m.σ (n i)) *
        tile (fun i => (n i, v i)) (s.b.state H m.smooth T)) := by
  have hm i := (s.ground m).add_mem (hp i) (hs.mem (v i))
  rw [hs.tile_input]
  apply Fills.mul_right
  convert hs.covers.fills_glow hv cap (fun i => (s.ground m).add_mem (hm i)
    (s.b.node_mem _ (n i))) using 2
  funext i
  rw [Function.comp_apply, hs.covers.add _ (hm i) _ (s.b.node_mem _ _),
    hs.covers.add _ (hp i) _ (hs.mem _)]
  rfl

omit [Split H] in
lemma common (hm : m.Valid)
    (p p' : I → G ι B) (hp : ∀ i, p i ∈ s.ground m) (hp' : ∀ i, p' i ∈ s.ground m)
    (n : I → s.b.Noise) (v v' : I → M)
    (per : ∀ i, Cong J.J0 (p i + m.m (v i)) (p' i + m.m (v' i)))
    (bit : ∀ u, m.smooth = some u → ∀ i, u.bit (v i) = u.bit (v' i)) :
    ∃ a : Canvas H I,
      Fills (tile (fun i => ((s.a.q (p i), n i), v i)) (s.input m J T x)) a ∧
      Fills (tile (fun i => ((s.a.q (p' i), n i), v' i)) (s.input m J T x)) a := by
  obtain ⟨a, h, h'⟩ := s.b.common_W H m.smooth hm.fair T 0 n v v' bit
  rw [Box.W_zero] at h h'
  refine ⟨_, (hs.fills hv cap p hp n v).trans (h.mul_left _), ?_⟩
  rw [glow_periodic
    (fun i => (s.ground m).add_mem ((s.ground m).add_mem (hp i) (hs.mem _))
      (s.b.node_mem _ _))
    (fun i => (s.ground m).add_mem ((s.ground m).add_mem (hp' i) (hs.mem _))
      (s.b.node_mem _ _))
    (fun i => (per i).add (.refl _))]
  exact (hs.fills hv cap p' hp' n v').trans (h'.mul_left _)

lemma uniform (hm : m.Valid) (u : m.Uniform (s.ground m) J.J0) :
    entropy (catPiece ..) (s.input m J T x) = 0 := by
  -- Choose a compensating permutation for each pair of catalyst values.
  let r := hs.covers.toValid.rep
  have mem c : r c ∈ s.ground m := hs.covers.rep_mem _
  choose g per bit using fun c d => u _ ((s.ground m).sub_mem (mem c) (mem d))
  have align (c d v) : Cong J.J0 (r c + m.m v) (r d + m.m (g c d v)) := by
    symm
    apply Cong.of_mem
    convert per c d v using 1
    abel

  -- Swap with a fresh letter.
  let I := (s.label M).prod s.a.C.lab
  let e : Gate I I :=
    ⟨⟨fun (((c, n), v), d) => (((d, n), g c d v), c),
      fun (((d, n), w), c) => (((c, n), (g c d).symm w), d),
      by rintro ⟨⟨⟨c, n⟩, v⟩, d⟩; simp,
      by rintro ⟨⟨⟨d, n⟩, w⟩, c⟩; simp⟩, True.intro⟩
  obtain ⟨a, h₁, h₂⟩ := hs.common hv cap hm
    (fun i : I => r i.1.1.1) (fun i => r i.2)
    (fun _ => mem _) (fun _ => mem _) (fun i => i.1.1.2)
    (fun i => i.1.2) (fun i => (e i).1.2)
    (fun _ => align ..) (fun _ hu _ => (bit _ _ _ hu _).symm)
  simp only [r, Catalyst.Valid.q_rep] at h₁ h₂

  let y : State H I := s.input m J T x ⊗ₑ 0
  have f₁ : Fills (tile id y) a := h₁.plus_right (fills_zero _ Prod.snd)
  have f₂ : Fills (tile e y) a := h₂.plus_right (fills_zero _ (fun i => (e i).2))
  have fixed : push e y = y := (tile_iff_push ..).mp
    (f₁.eq f₂ rfl (valid_tile_iff.mpr ⟨e, fun _ => rfl⟩)
      (above_tile.mpr ((hs.low hv cap).tens (lowAll_zero _ _))))
  have eq := entropy_push_of e ((catPiece ..).comp (.fst ..)) (.snd ..)
    (fun _ _ => Iff.rfl) y
  rw [fixed] at eq
  unfold y at eq
  rw [entropy_comp_fst, entropy_snd, lon_zero, neg_zero] at eq
  exact eq.symm

end Valid
end Stage

variable {m : Msg ι B M} {J : Mark ι B D}

lemma Stage.Valid.laws [Fintype ι] {s : Stage ι B} (hs : s.Valid m J)
    {w T} {x : State H D.lab} (hx : OK w m J T x) :
    StageLaws w m J T x s := by
  have := hx.good.split
  have := hx.good.control
  exact {
    low := hs.low hx.mark hx.caps
    catalyst := hs.catalyst hx.mark hx.caps
    ready := hs.ready hx.mark hx.caps
    uniform := hs.uniform hx.mark hx.caps hx.msg
    pad P f hf := hs.tile_pad P f hf (fun i : s.label (M.prod P) => i.1.1) (fun i => i.1.2)
      (fun i => i.2.1) (fun i => i.2.2)
    relabel := hs.input_pull
  }

lemma Catalyst.Covers.laws {K : ML ι B} {a : Catalyst ι B} (hc : a.Covers K J)
    (hv : J.Valid) : CoverLaws K a J where
  chart := hc.exists_chart hv
  signal := by
    intro R P e he H w good T x cap
    have := good.control
    exact he.push_signal cap
  caps := by
    intro H w good T x cap
    have := good.control
    exact hc.caps_signal hv cap
  precision := by
    intro D₀ J₀ _ H w good T x₀ x cap refine
    have := good.control
    exact ⟨hc.mono refine.le refine.period, refine.signal_eq cap hv hc⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression

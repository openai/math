module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StagePerturb
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wrapped

/-!
# Stepping a panel

The panel shape survives adding smooth steps to the message, with modified
coordinates: k translated by minus those steps and a wrap correction
to the outer coordinate. The new target state is close to the old
with the corresponding thermal translate, by small cost of the wrap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Canvas Lab

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit}
  {H : Geo finiteKit} {T w ε : ℝ} {x : State H D.lab}
  {m : Msg ι B M} {J : Mark ι B D}

namespace Panel
variable (p : Panel ι B M)

def targetW (J : Mark ι B D) (T : ℝ) (x : State H D.lab) (j : ℤ) :=
  push p.e.symm (p.o.signal J T x ⊗ₑ p.b.W H p.smooth T j)

def offset (σ : V ι) (j : ℤ) (u : p.U) : G ι B :=
  (match p.smooth with
    | none => 0
    | some s => s.offset σ j u, 0)

def nudge (j : ℤ) (u : p.U) := j • p.b.kick p.smooth u

def step (σ : V ι) (j : ℤ) := p.move σ (p.offset σ j) (p.nudge j)

namespace Valid
variable {p} (h : p.Valid m J) {s : Smooth ι M} (hs : m.smooth=some s)
  (j : ℤ)

include h hs

lemma distance :
    dist (p.target J T x) (p.targetW J T x j) =
      dist (p.b.translate H s T 0) (p.b.translate H s T j) := by
  let g := (p.e.trans (Gate.assoc ..).symm).trans (.swap ..)
  change _ = dist (p.b.W H (some s) T _) (p.b.W H (some s) T _)
  rw [target, targetW, dist_push, ←hs, h.smooth]
  erw [←dist_push (((Gate.refl _).prod g).trans (Gate.assoc ..).symm)
    (p.b.W H _ _ _) (p.b.W H _ _ _), p.b.pull_W_pad H p.smooth T g,
    p.b.pull_W_pad H p.smooth T g]
  simp

private lemma slide (u) (hj : |s.scale.step j| ≤ 1) :
    Cong (p.b.outer m.σ B) (p.b.node m.σ (p.nudge j u)) (p.offset m.σ j u) ∧
    ∀ i, |(p.offset m.σ j u).1 i| ≤ m.σ i := by
  have eq := h.smooth.symm.trans hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp eq
  simp only [offset, nudge, ht]
  constructor
  · exact Cong.of_mem (mem_grid_iff.mpr
      (Box.offset_cong h.msg.pos (ht ▸ h.supports) j u).mem)
  · intro i
    have h₁ := (scaled_abs_le _ _ i).trans ((Box.offset_le h.msg.pos t j u).trans hj)
    rwa [abs_div, abs_of_pos (h.msg.pos i), div_le_one (h.msg.pos i)] at h₁

lemma step (hj : |s.scale.step j| ≤ 1) : (p.step m.σ j).Valid (m.step s j) J where
  msg := h.msg.step _ _
  mark := h.mark
  le := h.le
  model := h.model
  addr v := by
    have eq : (m.step s j).m v = m.m v + p.offset m.σ j (p.u v) := by
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp (h.smooth.symm.trans hs)
      rw [offset, ht]
      exact Prod.ext rfl (add_zero _).symm
    rw [eq]
    exact (h.addr v).move h.model.toValid (h.slide hs j _ hj).1
  smooth := h.smooth
  supports := h.supports

variable (hj : |s.scale.step j| ≤ 1) (hb : p.b.Good ε)
include hj hb

private lemma offset_wrap :
    Wrapped (p.b.side m.σ)
      (fun z : p.b.noise.lab.prod p.U =>
        (p.b.adjust m.σ (p.offset m.σ j z.2) (z.1 + p.nudge j z.2) z.1).1) ε := by
  let e := Controller.drift p.b.noise (p.nudge j)
  refine ⟨p.b.side_pos h.msg.pos, fun z => ?_,
    fun z => (p.offset m.σ j z.2).1, fun z => p.b.point m.σ z.1, e.toEquiv,
    fun _ => p.b.point_inside h.msg.pos _, fun _ => rfl, fun _ => rfl, ?_⟩
  · have hh := p.b.adjust_mem (h.slide hs j z.2 hj).1 (z.1 + p.nudge j z.2)
    rw [add_sub_cancel_right] at hh
    exact mem_grid_iff.mp hh
  · refine fun i => FinLaw.expect_le _ (fun z _ => ((h.slide hs j z.2 hj).2 i).trans ?_)
    rw [Box.side, Cell.side, ←mul_assoc]
    exact le_mul_of_one_le_left (h.msg.pos i).le (hb i).1


lemma near_step [ReadingComparisonResults] (g : Good H w) (cap : Caps D x 0 T)
    (hp : 0 ≤ ε) :
    dist (p.targetW J T x j) ((p.step m.σ j).target J T x) ≤
      12 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w := by
  let := g.control
  let := g.split
  rw [←close_id_iff, targetW, target,
    tile_gate, tile_gate, tile_tens, tile_tens, Box.W, tile_push]
  simp_rw [Box.wind_symm_apply]
  refine (h.offset_wrap hs j hj hb).close_shift g hp cap.le
    (h.covers.caps_signal h.mark cap) (p.b.low_state H _ _ cap.le)
    (fun d => p.o.q (d, 0)) _ ?_
  intro v
  let k := p.k v
  let n := p.nudge j (p.u v)
  let a := p.offset m.σ j (p.u v)
  change p.c v + p.o.q ((p.b.adjust m.σ a (k - n + n) (k - n)).1, 0) =
    p.c v + p.o.q (p.b.adjust m.σ a k (k - n))
  rw [sub_add_cancel]
  congr 2
  exact Prod.ext rfl (by simp [Box.adjust, Box.node, a, offset])

end Valid
end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Compression

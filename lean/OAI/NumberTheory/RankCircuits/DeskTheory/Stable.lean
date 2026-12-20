module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Sees
public import OAI.NumberTheory.RankCircuits.DeskTheory.ScanFee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → Session S v Ω} {R : Arena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

namespace Sees

lemma stable (hx : Sees R x h a w) {z : Word S (Cp v.1) α} {F : Frame S} {U g}
    (window : F.Window U) (cont : Continuous g)
    (m : Meets w.N z F U g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in horizon, Meets ((x s).signal R h a) z F U (fun r => g r - ε) := by
  filter_upwards [hx.exposed, hx.lim.eventually (R.stable window cont m ε he)] with s o t
  exact t (o.realizable R)

variable {l : WLabel S} {f : α → Ainf v.1} {j : ℤ} {e d ε : ℝ}

lemma accepts (hx : Sees R x h a w) {n : ℕ} (m : l.Accepts w.N f j e d n) (he : 0 < ε) :
    ∀ᶠ s in horizon, l.Accepts ((x s).signal R h a) f j (e-ε) d n := by
  let z := (v.1.val : ℝ)^j
  let t := l.test f j 0 e d n
  have zm : Meets w.N t.word t.F t.U (fun r => z*e+d*r) := m
  have hp : 0 < z*ε := mul_pos (Model.scale_pos _ _) he
  filter_upwards [hx.stable t.window (by fun_prop) zm hp] with s g
  change Meets _ t.word t.F t.U (fun r => z*(e-ε)+d*r)
  simpa only [mul_sub, sub_add_eq_add_sub] using g

section
variable [World.Rules S v.1]

lemma to_hit (hx : Sees R x h a w)
    (ev : ∀ᶠ s in horizon, (x s).Has R h l e d (f ∘ a)) :
    w.Hit l e d f :=
  (pass_world w).mp (pass_lim hx.lim (ev.mono fun _ t => Session.has_comp.mp t))

lemma exact (hx : Sees R x h a w)
    (ev : ∀ᶠ s in horizon, (x s).c.Holds (S.core d) (f ∘ a)) :
    w.Hit l 0 (d-h) f := by
  apply hx.to_hit
  filter_upwards [hx.exposed,ev] with s o t
  exact (o.comp f).has_exact ⟨o.valid,t⟩

lemma of_hit (hx : Sees R x h a w) (hit : w.Hit l e d f) (he : 0 < ε) :
    ∀ᶠ s in horizon, (x s).Has R h l (e-ε) d (f ∘ a) := by
  obtain ⟨j,j₀,j₁⟩ :=
    ((l.eventually_ready v.1 e d).and (l.eventually_ready v.1 (e-ε) d)).exists
  have ev : ∀ᶠ s in horizon, ∀ n ∈ Set.Iio l.k,
      l.Accepts ((x s).signal R h a) f j (e-ε) d n :=
    (eventually_all_finite (Set.finite_Iio _)).mpr
      (fun n hn => hx.accepts ((pass_world w).mpr hit j j₀ n hn) he)
  filter_upwards [hx.exposed,ev] with s o t
  rw [(o.comp f).has_iff j₁]
  exact fun n hn => (accepts_map ..).mp (t n hn)

end

variable {y : Clock → Session S v Ω}

def Spectator (x y : Clock → Session S v Ω) :=
  ∀ᶠ s in horizon, (x s).Sub (y s) ∧ (y s).valid

lemma scan_le [World.Rules S v.1] (hx : Sees R x h a w) (hy : Spectator x y)
    (r : l.Ready v.1 j 0 d) {b c : ℝ} (sl : Slack l b c) {m : ℕ} (hm : m ≤ l.k)
    (low : w.Hit {l with k := m} 0 d f)
    (full : w.Hit l (-b) (d-c) f)
    {z : ℝ} (lim : Tendsto (fun s =>
      ((y s).ask (l.compile (f ∘ a) j h 0 d)).cost R - (y s).cost R) horizon (𝓝 z)) :
    z ≤ ((l.k-m:ℕ):ℝ) * scanFee l b c := by
  let fee (ε : ℝ) :=
    m * scanFee l ε 0 + ((l.k-m:ℕ):ℝ) * scanFee l (b+ε) c
  have cont : Continuous fee := by unfold fee scanFee; fun_prop
  suffices z ≤ fee 0 by simpa [fee, scanFee] using this
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,hx.of_hit low he,hx.of_hit full he] with s sy o vl vf
  unfold fee
  rw [sub_le_iff_le_add', ← add_assoc]
  refine ((o.comp f).sub sy.1 sy.2).partial_scan r ?_ ?_ hm ?_ ?_
  · intro q hq
    linarith only [sl q hq, he]
  · rw [show 0-(b+ε) = -b-ε by ring]
    exact vf.subsession (o.comp f) sy.1 sy.2
  · intro q hq
    simpa using he.le
  · rw [sub_zero]
    exact vl.subsession (o.comp f) sy.1 sy.2

lemma bit_le (hx : Sees R x h a w) (hy : Spectator x y)
    (F : Frame S) (hd : h ≤ d) (g : α → Bool)
    (bit : ∀ b : Band, w.N ((Word.leaf (fun j => if g j then 1 else 0)).cut F
      (F.slab b) (F.slab_cell b)) ≤ Real.exp (-((d-h)*b.a)))
    {z : ℝ} (lim : Tendsto (fun s =>
      ((y s).put (send d (g ∘ a))).cost R - (y s).cost R) horizon (𝓝 z)) :
    z ≤ 0 := by
  rcases hd.eq_or_lt with rfl|lt
  · apply le_of_tendsto lim
    filter_upwards [hy,hx.exposed] with s sy o
    exact sub_nonpos.mpr (R.free sy.2 (((o.sub sy.1 sy.2).comp g).held)).le
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro ε he
  obtain ⟨bs,copy⟩ := R.copy_bit F (d-h) ε (by linarith) he
  let t (b : Band) : Word S (Cp v.1) α :=
    (Word.leaf (fun j => if g j then 1 else 0)).cut F (F.slab b) (F.slab_cell b)
  have ev : ∀ᶠ s in horizon, ∀ b ∈ (↑bs : Set Band),
      (x s).signal R h a (t b) ≤ Real.exp (ε-(d-h)*b.a) := by
    refine (eventually_all_finite bs.finite_toSet).mpr fun b _ =>
      (hx.atWord (t b)).eventually (ge_mem_nhds ((bit b).trans_lt ?_))
    exact Real.exp_lt_exp.mpr (by linarith)
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,ev] with s sy o r
  rw [sub_le_iff_le_add', show d = h + (d-h) by ring]
  refine copy sy.2 ((o.sub sy.1 sy.2).comp g).held ?_
  exact fun i hi => (o.sub_signal R sy.1 sy.2 (t i)).trans (r i hi)

end Sees

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Hearing
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Safe

/-! Getting hearings in auxiliary forums sent to either side of middle pitch.
Return prices individually at the centre of the forum; transfer back increments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station.State

variable {e : Station P} (y : e.State) (b : Ori) (j : ℕ) (t : ℝ)

def probe : Probe e.g y.A :=
  ⟨_, e.showGas (e.scalar j (dial b t)), pivot e.c y.p b ∘ e.row b⟩

lemma term_probe (h : e.Fit) (d B) :
    y.term b d (e.scalar j (dial b t)) B =
      (y.probe b j t).slot y.y d B + plain e.W e.c b (e.scalar j (dial b t)) := by
  rw [term, ask]
  change _ + (e.g.F.slot _).rank * _ = _
  rw [h.box_rank, one_mul]
  rfl

lemma hear_probe {F : Forum e.g} (r : F.scene.rank = 1) (n) :
    y.hear F b n j t =
      F.cost y.y n (y.probe b j t) + plain e.W e.c b (e.scalar j (dial b t)) := by
  rw [hear, ask]
  change _ + F.scene.rank * _ = _
  rw [r, one_mul]
  rfl

end Station.State

namespace Farm

open Analysis.Langlands

variable (f : Farm P U)

lemma tiny_eps {x} (h : Negligible f.s.M (U.cls x)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, |x i| ≤ ε := by
  have g := f.s.m_huge.negligible_iff.mp h 1
  rw [pow_one, ← one_div, Frame.M] at g
  ultra at g
  filter_upwards [g, (f.lim_M.const_div_atTop 1).eventually (ge_mem_nhds he)]
    with i hi hu using hi.trans hu

lemma cost_eps {x y} (h : f.s.CostLE (U.cls x) (U.cls y)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, x i ≤ y i + ε := by
  filter_upwards [f.cost_le h 1, (f.lim_H.const_div_atTop 1).eventually (ge_mem_nhds he)]
    with i hi hu
  rw [pow_one] at hi
  exact hi.trans (add_le_add le_rfl hu)

def Supply := ∀ d, f.s.Supply d (fun _ p => p ∈ P.sig.good)

variable {f}

lemma Healthy.test (h : f.Healthy) (y : f.State) (b j t) :
    f.s.Test (g := f.geo) (fun i => (y i).probe b j t) :=
  ⟨h.tame_safe (h.ok.mono fun _ hi => hi.safe_scalar ..), _, f.moderate_bound,
    fun _ => h.soft_safe (h.ok.mono fun _ hi => hi.safe_pivot ..)⟩

lemma Pulsed.remote {y : f.State} (h : f.Pulsed y)
    {B : I → Box} {b} (hb : ∀ᶠ i in U.f, (f i).Remote (side b) (B i))
    {j} (hj : j = E.level b ∨ b = .low ∧ j = 1) {t} (ht : 0 ≤ t) :
    AtMost U (fun i => (y i).term b (side b) ((f i).scalar j (dial b t)) (B i))
      (Real.exp (-2*t) / 2) := by
  cases b
  · exact h.low hb (hj.elim Or.inr (fun g => .inl g.2)) ht
  · rcases hj with rfl|⟨⟨⟩,_⟩
    exact h.high hb ht

namespace Pulsed

variable {y : f.State} {B : I → Box}

variable (h : f.Pulsed y) (u : f.Healthy) (hb : f.s.Mid B)
include h u hb

lemma hearing {b} {F : f.Hall}
    (g : f.s.Return (fun i => (y i).y) (side b) B F)
    (hp : ∀ᶠ i in U.f, (F i).p ∈ P.sig.good) : Hearing y B b F := by
  refine ⟨u,hb,g.valid,hp,?_⟩
  intro n j t hn hj ht r hr
  have hrem : ∀ᶠ i in U.f, (f i).Remote (side b) ((F i).target (n i)) := by
    filter_upwards [g.valid, hn] with i v l using v.remote l.1 l.2
  obtain ⟨r',hr',lt⟩ := exists_between hr
  have cheap := f.cost_eps (g.cost _ (u.test y b j t) hn) (sub_pos.mpr lt)
  filter_upwards [h.remote hrem hj ht _ hr', cheap, g.valid, u.often] with i l c v hi
  rw [(y i).term_probe _ _ _ hi] at l
  rw [hears, (y i).hear_probe _ _ _ v.rank]
  exact (add_le_add c le_rfl).trans (by linarith only [l])

variable [Auxiliary] (hm : f.s.Mini (fun i => (B i).band)) (hs : f.Supply)
include hm hs

omit h u hb hm hs [Auxiliary] in
def Returns (y : f.State) (B : I → Box) (F : f.Hall) (b : Ori) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, |f.mid y B b t i - hears y F b 0 (E.level b) t i| ≤ ε

lemma hall (b : Ori) (t v : ℝ) :
    ∃ F, Hearing y B b F ∧ Returns y B F b t ∧ Returns y B F b v := by
  obtain ⟨F,g,hp,kt,kv⟩ := Auxiliary.get f.s f.geo (fun i => (y i).y) (side b) B
    (fun _ p => p ∈ P.sig.good) _ _
    (u.often.mono fun _ hi => hi.sound) (u.often.mono fun _ hi => hi.nesting)
    u.budget h.ground hb hm (hs _) (u.often.mono fun _ hi => hi.good)
    (u.test y b (E.level b) t) (u.test y b (E.level b) v)
  have one (r) (k : f.s.Kept (fun i => (y i).y) B F (fun i => (y i).probe b (E.level b) r)) :
      Returns y B F b r := by
    intro ε he
    filter_upwards [f.tiny_eps k he, g.valid, u.often] with i l val hi
    rw [hears, (y i).hear_probe _ _ _ val.rank, mid, (y i).term_probe _ _ _ hi,
      add_sub_add_right_eq_sub]
    exact l
  exact ⟨F, h.hearing u hb g hp, one _ kt, one _ kv⟩

variable [PriceAPI]

lemma mini_absolute :
    ∀ᶠ i in U.f, f.mid y B .low 0 i ≤ (f i).M ^ 57 := by
  obtain ⟨F,g,k,-⟩ := h.hall u hb hm hs .low 0 0
  filter_upwards [g.absolute, k 1 zero_lt_one] with i l r using
    (sub_le_iff_le_add'.mp (abs_le.mp r).2).trans l

lemma mini_probe [Realizable] (b : Ori) {t v : ℝ} (ht : 0 < t) (hv : t ≤ v) :
    AtMost U (fun i => f.mid y B b t i - f.mid y B b v i)
      (Real.exp (-2*t) / 2) := by
  intro r hr
  obtain ⟨F,g,kt,kv⟩ := h.hall u hb hm hs b t v
  obtain ⟨r',hr',lt⟩ := exists_between hr
  have he := half_pos (sub_pos.mpr lt)
  filter_upwards [g.probe ht hv _ hr', kt _ he, kv _ he] with i l t' v'
  linarith only [l, (abs_le.mp t').2, (abs_le.mp v').1]

end Pulsed
end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

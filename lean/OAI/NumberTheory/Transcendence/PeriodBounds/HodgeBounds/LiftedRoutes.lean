module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutes
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Lifting and itineraries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Metric

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

theorem MarkedLines.Punctured.path (h : P.Punctured) (t : T) :
    IsPathConnected (P.U t : Set ℂ) := by
  obtain ⟨D, _, _, p, -, -, hp⟩ := h
  have eq : (P.U t : Set ℂ) = (range fun d => p d t)ᶜ := by
    ext z
    change z ∈ P.U t ↔ _
    simp [hp, eq_comm]
  rw [eq]
  exact (countable_range _).isPathConnected_compl_of_one_lt_rank (by simp)

/-- A lift to the markings. Used with the uniformizing projection `p`. -/
structure MaskedCompletion (P : MarkedLines T) {t : T} {H : Type} [TopologicalSpace H] (p : H → P.U t) where
  mark : H → P.Y
  continuous : Continuous mark
  over (z) : P.co (mark z) = (t, (p z).1)

variable {t : T} {H : Type} [TopologicalSpace H] {p : H → P.U t}

namespace MaskedCompletion

theorem exists_mark [SimplyConnectedSpace H] [LocallyPathConnectedSpace H] (hp : Continuous p)
    {z : H} {x : P.Y} (hx : P.co x = (t, (p z).1)) :
    ∃ L : MaskedCompletion P p, L.mark z = x := by
  let g : C(H, P.dom) := ⟨fun z => ⟨(t, p z), (p z).2⟩, by fun_prop⟩
  obtain ⟨m,hm,h⟩ := (P.cover.existsUnique_continuousMap_lifts g z x (Subtype.ext hx)).exists
  exact ⟨⟨m, m.continuous, fun w => congrArg Subtype.val (congrFun h w)⟩, hm⟩

variable (L : MaskedCompletion P p)

lemma base (z) : P.base (L.mark z) = t := (Prod.mk.inj (L.over z)).1
lemma coord (z) : P.z (L.mark z) = p z := (Prod.mk.inj (L.over z)).2

theorem step (hp : IsCoveringMap p) {a : H} {y : P.Y}
    (h : SmallStep P.co (L.mark a) y) :
    ∃ b : H, L.mark b = y ∧ SmallStep (fun z => (t,(p z).1)) a b := by
  unfold SmallStep at *
  rw [L.over] at h
  let u := (p a).1
  let v := P.z y
  let D := ball u (16 * dist u v)
  obtain ⟨ne,g,hg,hq,hu,hv⟩ := h
  have d : 0 < dist u v := dist_pos.mpr ne
  have mu : u ∈ D := mem_ball_self (by positivity)
  have mv : v ∈ D := by
    rw [show D = _ from rfl, mem_ball, dist_comm]
    linarith
  have : ContractibleSpace D := (convex_ball ..).contractibleSpace ⟨_,mu⟩
  have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  have ok (z : D) : z.val ∈ P.U t := by
    change (t,z.val) ∈ P.dom
    have hx : P.co (g z) = (t,z.val) := hq z z.property
    rw [← hx]; exact (P.loc _).2
  let G : C(D,P.U t) := ⟨fun z => ⟨z,ok z⟩, by fun_prop⟩
  obtain ⟨f,ha,hf⟩ := (hp.existsUnique_continuousMap_lifts G ⟨_,mu⟩ a rfl).exists
  have eq (z) : (p (f z)).1 = z := congrArg Subtype.val (congrFun hf z)
  have coincide : L.mark ∘ f = D.domRestrict g := by
    apply P.cover.eq_of_comp_eq (L.continuous.comp f.continuous) hg.domRestrict _ ⟨_,mu⟩
    · rw [Function.comp_apply, ha]; exact hu.symm
    · funext z
      apply Subtype.ext
      change P.co (L.mark (f z)) = P.co (g z)
      rw [L.over,eq,hq z z.property]
  refine ⟨_, (congrFun coincide ⟨v,mv⟩).trans hv, ?_⟩
  dsimp only
  rw [eq]
  classical
  let F z := if hz : z ∈ D then f ⟨z,hz⟩ else a
  have e (z) (hz : z ∈ D) : F z = f ⟨z,hz⟩ := dite_eq_left hz
  refine ⟨ne,F,?_,?_,(e u mu).trans ha,e v mv⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show D.domRestrict F = f from funext fun z => e z z.property) ▸ f.continuous
  intro z hz; rw [e z hz,eq]

theorem lift_run (hp : IsCoveringMap p) {Z : Type} {s : Stem Z} {f : Z → ℂ} {a : H} {x : P.Y}
    (ha : L.mark a = x) (r : s.Run f x) (hr : r.Short) :
    ∃ v : Fin (s.n+1) → H, v 0 = a ∧ (∀ i, L.mark (v i) = r.node i) ∧
      ∀ i : Fin s.n, SmallStep (fun z => (t,(p z).1)) (v i.castSucc) (v i.succ) := by
  let V i := {b // L.mark b = r.node i}
  let R := SmallStep (fun z => (t,(p z).1))
  have next (i : Fin s.n) (b : V i.castSucc) : ∃ c : V i.succ, R b.val c.val := by
    have h := (hr i).step ((r.over _).trans (r.over _).symm)
    rw [← b.property] at h
    obtain ⟨c,hc,h⟩ := L.step hp h
    exact ⟨⟨c,hc⟩, h⟩
  choose w hw using next
  let v := Fin.induction (motive := V) ⟨a,ha.trans r.source.symm⟩ w
  refine ⟨fun i => (v i).val, rfl, fun i => (v i).property, ?_⟩
  intro i
  change R (v i.castSucc).val (v i.succ).val
  rw [show v i.succ = _ from Fin.induction_succ ..]
  exact hw i (v i.castSucc)

end MaskedCompletion

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

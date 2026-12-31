module

public import OAI.NumberTheory.Langlands.LMS.Stage.Extend
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Properties of distinguished points

Closed under ordinary operations. Also two specific pullbacks,
for split comparisons and reference cost comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {V : Type} {n : V → ℝ}
  {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Stage C n} {T : Stage D n}

namespace Candidate

theorem exists_pad_pair (k : Candidate S) (p : RefSite V) {A B : Row C}
    (x : k.Pt p A) (y : k.Pt p B)
    (hx : (k.sys p).Centered x) (hy : (k.sys p).Centered y) :
    ∃ m : k.TestPad, m.pt false p A = x ∧ m.pt true p B = y := by
  classical
  let X q U := {z : k.Pt q U // (k.sys q).Centered z}
  let zero (q U) : X q U := ⟨0, (k.sys q).centered_zero _⟩
  let w : Bool → (q : RefSite V) → (U : Row C) → X q U
    | false => Function.update zero p (Function.update (zero p) A ⟨x, hx⟩)
    | true => Function.update zero p (Function.update (zero p) B ⟨y, hy⟩)
  refine ⟨⟨fun b q U => (w b q U).val, fun b q U => (w b q U).property⟩, ?_, ?_⟩
  · show (w false p A).val = x
    simp [w]
  · show (w true p B).val = y
    simp [w]

theorem exists_pad (k : Candidate S) (p : RefSite V) {A : Row C}
    (x : k.Pt p A) (hx : (k.sys p).Centered x) :
    ∃ m : k.TestPad, m.pt false p A = x := by
  obtain ⟨m, h, -⟩ := k.exists_pad_pair p x x hx hx
  exact ⟨m, h⟩

end Candidate

namespace Hull

open Candidate

variable {k : Candidate S} {A B : Row C}

variable {p : RefSite V} {H : Hull k}

theorem Named.centered {x : k.Pt p A} (hx : H.Named p x) : (k.sys p).Centered x := by
  obtain ⟨m, -, b, rfl⟩ := hx
  exact m.centered b p A

theorem named_pt (H : Hull k) {m : k.TestPad} (hm : m ∈ H.names) (p A) :
    H.Named p (m.pt false p A) :=
  ⟨m, hm, _, rfl⟩

private theorem copy (H : Hull k) (x : ℕ → k.TestPad) (hx : ∀ i, x i ∈ H.names)
    (y : k.Pt p A) (hy : (k.sys p).Centered y) :
    ∃ u, u.pt false p A = y ∧ ∃ m ∈ H.names, ∀ q, k.see q x u → k.see q x m := by
  obtain ⟨u, h⟩ := k.exists_pad p y hy
  exact ⟨u, h, H.reflects id (S.tests.preserves_id k) x hx u⟩

theorem named_seed (H : Hull k) (p : RefSite V) {x : S.sys p A}
    (hx : (S.sys p).Centered x) : H.Named p (k.j.map p x) := by
  obtain ⟨a, ha⟩ := H.nonempty
  obtain ⟨u, hu, m, hm, h⟩ := H.copy _ (fun _ => ha) (k.j.map p x) (k.j.centered p hx)
  specialize h (.seed p x hx 0) (by rw [see, hu, dist_self])
  rw [see, dist_eq_zero] at h
  rw [← h]
  exact H.named_pt hm p A

theorem named_zero (H : Hull k) (p A) : H.Named p (0 : k.Pt p A) := by
  rw [← k.j.map_zero]
  exact H.named_seed p ((S.sys p).centered_zero A)

theorem Named.act {x : k.Pt p A} (hx : H.Named p x) (e : Row.Iso A B) :
    H.Named p ((k.sys p).act (k.reg.iso e) x) := by
  obtain ⟨a, ha, b, rfl⟩ := hx
  obtain ⟨u, hu, m, hm, h⟩ := H.copy _ (fun _ => ha) _
    ((a.centered b p A).act (k.reg.iso e))
  specialize h (.act p e (0, b) 0) (by rw [see, hu]; exact dist_self _)
  rw [see, dist_eq_zero] at h
  exact ⟨m, hm, _, h⟩

theorem Named.sun {x : k.Pt .gen A} (hx : H.Named .gen x) (p : RefSite V) :
    H.Named p (k.T.sun p x) := by
  obtain ⟨a, ha, b, rfl⟩ := hx
  obtain ⟨u, hu, m, hm, h⟩ := H.copy _ (fun _ => ha) _
    (((k.T.sun p).centered_iff _).mpr (a.centered b .gen A))
  exact ⟨m, hm, _, h (.sun p A (0, b)) hu⟩

theorem Named.mul {x : k.Pt p A} {y : k.Pt p B}
    (hx : H.Named p x) (hy : H.Named p y) :
    H.Named p (A := A * B) ((k.sys p).regMul k.reg x y) := by
  obtain ⟨a, ha, b, rfl⟩ := hx
  obtain ⟨c, hc, d, rfl⟩ := hy
  let f : ℕ → k.TestPad
    | 0 => a
    | _ + 1 => c
  have hf : ∀ i, f i ∈ H.names := by
    intro i
    cases i
    · exact ha
    · exact hc
  obtain ⟨u, hu, m, hm, h⟩ := H.copy f hf _
    (((a.centered b p A).mul (c.centered d p B)).act (k.reg.mulIso A B))
  exact ⟨m, hm, _, h (.mul p A B (0, b) (1, d)) hu⟩

theorem copy_dist {x : ℕ → k.Pt p A} (hx : ∀ i, H.Named p (x i))
    (y : k.Pt p A) (hy : (k.sys p).Centered y) :
    ∃ z, H.Named p z ∧ ∀ i, dist z (x i) = dist y (x i) := by
  choose a ha b hb using hx
  obtain ⟨u, hu, m, hm, h⟩ := H.copy a ha y hy
  refine ⟨_, H.named_pt hm p A, fun i => ?_⟩
  have he : k.reg.iso (Row.Iso.refl A) = .refl _ := k.reg.iso_id A
  specialize h (.act p (.refl A) (i, b i) (dist y (x i)))
  rw [see, see, he, (k.sys p).act_refl, hb, hu] at h
  exact h rfl

theorem closed (H : Hull k) (p A) : IsClosed {x : k.Pt p A | H.Named p x} := by
  apply IsSeqClosed.isClosed
  intro x y hx he
  have hy : (k.sys p).Centered y := ((k.sys p).isClosed_centered _).isSeqClosed
    (fun i => Named.centered (hx i)) he
  obtain ⟨z, hz, h⟩ := copy_dist (H := H) hx y hy
  have h' : z = y :=
    tendsto_nhds_unique
      (tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp he).congr (fun i => by
          rw [dist_comm _ z, h, dist_comm]))) he
  exact h' ▸ hz

private theorem copy_dist₂ {a b y : k.Pt p A}
    (ha : H.Named p a) (hb : H.Named p b) (hy : (k.sys p).Centered y) :
    ∃ z, H.Named p z ∧ dist z a = dist y a ∧ dist z b = dist y b := by
  let x : ℕ → k.Pt p A
    | 0 => a
    | _ + 1 => b
  have hx (i) : H.Named p (x i) := by
    cases i
    · exact ha
    · exact hb
  obtain ⟨z, hz, h⟩ := copy_dist hx y hy
  exact ⟨z, hz, h 0, h 1⟩

theorem geoConvex (H : Hull k) (p A) : GeoConvex {x : k.Pt p A | H.Named p x} := by
  intro a ha b hb t ht ht'
  obtain ⟨z, hz, h, h'⟩ := copy_dist₂ (H := H) ha hb
    ((Named.centered ha).interp (Named.centered hb) t)
  rw [← eq_interp ht ht' (h.trans (dist_interp_left _ _ ht ht')).le
      (h'.trans (dist_interp_right _ _ ht ht')).le]
  exact hz

theorem Named.dilate {x : k.Pt .gen A} (hx : H.Named .gen x) (t : ℝ) :
    H.Named .gen (dilate t x) := by
  rw [← dilate_clamp]
  obtain ⟨z, hz, h, h'⟩ := copy_dist₂ (H.named_zero .gen A) hx
    (hx.centered.dilate (max t 0))
  have ht := le_max_right t 0
  rw [← IsRadialPoint.eq ⟨h.trans (dist_dilate_zero _ ht), h'.trans (dist_dilate_self _ ht)⟩ ht]
  exact hz

variable (H) (j : Jump k.T T) (hj : j.Admissible)
include hj

theorem pull_split {x : k.Pt p (A * B)} (hx : H.Named p x)
    {y : T.sys p (j.reg.row (k.row A))} {z : T.sys p (j.reg.row (k.row B))}
    (hy : (T.sys p).Centered y) (hz : (T.sys p).Centered z) :
    ∃ (y' : k.Pt p A) (z' : k.Pt p B), H.Named p y' ∧ H.Named p z' ∧
      dist x ((k.sys p).regMul k.reg y' z') =
        dist (j.map p x) ((T.sys p).regMul (k.reg.seq j.reg) y z) := by
  obtain ⟨a, ha, b, rfl⟩ := hx
  obtain ⟨u, rfl, rfl⟩ := (k.extend j hj).exists_pad_pair p (A := A) (B := B) y z hy hz
  obtain ⟨m, hm, h⟩ := H.pull j hj _ (fun _ => ha) u
  exact ⟨_, _, H.named_pt hm p A, ⟨m, hm, true, rfl⟩, h (.split p A B (0, b) _) rfl⟩

theorem pull_obj (r : RefSpec V) (z : k.T.Refs r (k.row A))
    (hz : ∀ i, H.Named _ (z i))
    {x : T.G (j.reg.row (k.row A))} (hx : T.G.Centered x) :
    ∃ y : k.Pt .gen A, H.Named .gen y ∧
      obj (k.T.cost r z) y ≤ obj (T.cost r (fun i => j.map _ (z i))) x := by
  choose a ha b hb using hz
  obtain ⟨e, he⟩ := exists_surjective_nat (Option r.ι)
  obtain ⟨a₀, ha₀⟩ := H.nonempty
  let c : ℕ → k.TestPad := fun l => (e l).elim a₀ a
  have hc (l) : c l ∈ H.names := by
    unfold c
    cases e l with
    | none => exact ha₀
    | some i => exact ha i
  obtain ⟨u, hu⟩ := (k.extend j hj).exists_pad .gen (A := A) x hx
  obtain ⟨m, hm, h⟩ := H.pull j hj c hc u
  let y := m.pt false .gen A
  have ht : k.T.ht.h y ≤ T.ht.h x :=
    h (.height A (T.ht.h x)) (by rw [see, hu]; exact le_rfl)
  have hn : dist y 0 = dist x 0 := by
    have hh := h (.seed .gen 0 (S.G.centered_zero A) (dist x 0))
    rw [see, see, (k.extend j hj).j.map_zero, k.j.map_zero, hu] at hh
    exact hh rfl
  have hJ (i) : k.T.J _ y (z i) = T.J _ x (j.map _ (z i)) := by
    obtain ⟨l, hl⟩ := he (some i)
    have eq : c l = a i := by unfold c; rw [hl]; rfl
    specialize h (.J (r.site i) A (l, b i) (T.J _ x (j.map _ (z i))))
    change
      T.J _ (u.pt false .gen A) (j.map _ ((c l).pt (b i) (r.site i) A)) = _ →
        k.T.J _ y ((c l).pt (b i) (r.site i) A) = _ at h
    rw [hu, eq, hb] at h
    exact h rfl
  refine ⟨y, H.named_pt hm .gen A, ?_⟩
  rw [obj, obj, cost_eq, cost_eq, hn]
  simp_rw [hJ]
  exact add_le_add (add_le_add ht le_rfl) le_rfl

end Hull
end OAI.NumberTheory.Langlands.LMS.Stage

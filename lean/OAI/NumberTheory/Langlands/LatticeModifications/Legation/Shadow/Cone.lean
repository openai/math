module

import OAI.NumberTheory.Langlands.ObsBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Shadow

/-!
# Shadow cone

Test: candidate contains a cut specialized from the source winning in the source,
and pays rank budget. Literal countable agenda via first n source tests.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open Supply Tender _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {X Y Z : WireSys B.N} {D : Type}

namespace Shadow

def ceiling (R : Row S Z) (w : Sigils) (n : ℕ) : ℝ :=
  (R.t.sched.harvest w.forget + Query.toll n) * R.t.unit B.gears w

def cap (R : Row S Z) : Quote S X :=
  fun w n x => rk x ≤ ceiling R w n

def cone (R : Row S Z) (q : Quote S Y) (k : Y.Spec Z) (g : X.Emb Z) :
    Quote S X :=
  fun w n x => cap R w n x ∧ ∃ y, k.sp y ≤ g x ∧ ∀ m < n, q w m y

variable {I : Type} {U : UFrame I}
  {q : Quote S Y} {k : Y.Spec Z} {g : X.Emb Z} {R : Row S Z}
  {r : D → Row S Z} {d : D} {f : Face} {A : Badges} {z : I → Badge → ℕ}

section
variable (q) (k) (g)
abbrev Fiber (w : Sigils) (x : B.Cuts S X w) :=
  {y : B.Cuts S Y w // k.sp y ≤ g x}

local instance fiberNE (w : Sigils) (x : B.Cuts S X w) : Nonempty (Fiber k g w x) :=
  ⟨⊥, by rw [SpMap.sp_bot]; exact bot_le⟩

def lift (w : Sigils) (x : B.Cuts S X w) (j : ℕ) : Fiber k g w x :=
  Query.pick (fun n y => q w n y.val) j
end
attribute [local instance] fiberNE

omit [VelocityKit] in
lemma pass_lift {x} (h : Pass (fun _ => cone R q k g) U A z x)
    {j : I → ℕ} (hj : Tendsto j U.f atTop) :
    Pass (fun _ => q) U A z (fun i => (lift q k g _ (x i) (j i)).val) := by
  have hp : Query.Possible U.f
      (fun i n (y : Fiber k g _ (x i)) => q _ n y.val) :=
    fun n => (h n).mono (fun _ hn => by
      obtain ⟨y, he, hy⟩ := hn.2
      exact ⟨⟨y,he⟩, hy⟩)
  exact hp.pass hj

omit [VelocityKit] in
lemma pass_iff [U.CI] (x) :
    Pass (fun _ => cone R q k g) U A z x ↔
    Pass (fun _ => cap R) U A z x ∧
      ∃ y, Pass (fun _ => q) U A z y ∧ ∀ᶠ i in U.f, k.sp (y i) ≤ g (x i) := by
  constructor
  · intro h
    refine ⟨fun n => (h n).mono (fun _ hn => hn.1), ?_⟩
    obtain ⟨j, hj⟩ := UFrame.CI.exists_tendsto U
    exact ⟨_, pass_lift h hj, Eventually.of_forall fun i => (lift q k g _ (x i) (j i)).property⟩
  · rintro ⟨c, y, h, e⟩ n
    have : ∀ᶠ i in U.f, ∀ m : Fin n, q (lot A z i) m (y i) :=
      eventually_all.mpr fun m => h m
    filter_upwards [c n, e, this] with i hc he t
    exact ⟨hc, y i, he, fun m hm => t ⟨m, hm⟩⟩

omit [GenericKit] [VelocityKit] in
lemma ci (hz : Rate U f A z) : U.CI := by
  have : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := hz.single
    simp [Badges.slots] at this
  obtain ⟨b,hb⟩ := this
  exact (hz.flight.big b hb).ci

omit [VelocityKit] in
lemma cap_test (w : Sigils) (n : ℕ) (x) :
    cap (X := X) R w n x ↔
    rk ((behind R g).turn x) ≤ ceiling R w n := by
  rw [WireSys.Emb.rk_app]; rfl

lemma rich (h : Shadow f q k g r d) :
    Rich (fun _ => cone (r d) q k g) U f := by
  intro A z hz
  obtain ⟨y, x, hy, hx, he⟩ := h.earns U hz
  have := ci hz
  refine ⟨x, (pass_iff _).2 ⟨?_, y, hy, he⟩⟩
  exact fun n => (hx n).mono (fun _ hn => (cap_test (g := g) ..).mpr hn.1)

lemma refines (h : Shadow f q k g r d) (i) :
    Refines (fun _ => cone (r d) q k g)
      (fun _ => (behind (r i) g).toll) U f := by
  intro A z hz x hx
  have := ci hz
  obtain ⟨hc, y, hy, he⟩ := (pass_iff _).1 hx
  intro n
  filter_upwards [hc n, h.transfers U hz y hy i n, he] with j hr hu hl
  refine ⟨(cap_test (g := g) (R := r i) ..).mp ?_, ?_⟩
  · unfold cap ceiling Terrain.unit at hr ⊢
    rw [h.sched i]; exact hr
  · intro a ha
    exact (gap_anti_right ((r i).turn.app_le_app.mpr hl) _).trans (hu.2 a ha)

section
omit [VelocityKit] [GenericKit]
variable (lib : ∀ w, (B.lib S).Strong w)
include lib

lemma span {a w : Sigils} (aw : a ⊆ w) {y : Y.pred ((B.lib S).v a)} {x}
    (h : k.sp y ≤ g x) :
    k.sp ((B.lib S).spanCut Y w y) ≤ g ((B.lib S).spanCut X w x) := by
  have cat : CatWords a (w \ a) w :=
    ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset aw⟩
  have iso := (lib w).mul_iso cat (by rfl)
  have e : k.sp ((B.lib S).spanCut Y w y) =
      (B.lib S).spanCut Z w (k.sp y) :=
    (k.sp_map_iso iso.iso (Y.ten.cyl _ y)).trans
      (congrArg _ (k.sp_cyl _ y))
  rw [e, Ordinary.emb_spanCut]
  exact (B.lib S).spanCut_mono Z w h

open Ordinary

set_option backward.isDefEq.respectTransparency.types false in
lemma bound_le {v : (script (B.lib S) Y).Plan} {u : (script (B.lib S) X).Plan}
    (h : ∀ a, k.sp (v a) ≤ g (u a)) (w) :
    k.sp (bound (B.lib S) Y w (plug _ _ v)) ≤ g (bound (B.lib S) X w (plug _ _ u)) := by
  rw [emb_bound]
  apply (le_bound _ _).mpr
  intro a ha
  rw [← emb_spanCut]
  refine (k.mono ((le_bound _ _).mp le_rfl a ha)).trans (span lib ha.1 ?_)
  unfold plug
  split
  · simp
  · exact h _

omit lib in
lemma tie_eq {w} (hw : Single w) (x : X.pred ((B.lib S).v w)) (u) :
    (B.script S X).tie w x u = (x ⊓ bound (B.lib S) X w (plug _ _ u) : X.pred ((B.lib S).v w)) :=
  ite_eq_left hw

lemma tie_le {w} (hw : Single w) {y : Y.pred ((B.lib S).v w)} {x}
    {v : (B.script S Y).Plan} {u : (B.script S X).Plan}
    (h : k.sp y ≤ g x) (hs : ∀ a, k.sp (v a) ≤ g (u a)) :
    k.sp ((B.script S Y).tie w y v) ≤ g ((B.script S X).tie w x u) := by
  rw [tie_eq hw, tie_eq hw, g.app_inf]
  exact (k.sp_inf_le ..).trans (inf_le_inf h (bound_le lib hs _))
end

lemma supple_cone (h : Shadow f q k g r d) (lib : ∀ w, (B.lib S).Strong w) :
    Supple (fun _ => cone (r d) q k g) U f := by
  intro A z hz x hx u hu
  have single (i) : Ordinary.Single (lot A z i) := by
    unfold Ordinary.Single lot
    rw [Badges.forget_withZoom]
    exact hz.single
  have := ci hz
  obtain ⟨j, hj⟩ := UFrame.CI.exists_tendsto U
  let v (i) : (B.script S Y).Plan :=
    fun a => (lift q k g _ (u i a) (j i)).val
  obtain ⟨hc, y, hy, he⟩ := (pass_iff _).mp hx
  refine (pass_iff _).mpr ⟨?_, _, h.supple U A z hz y hy v
    (fun a ha s => pass_lift (hu a ha s) hj), ?_⟩
  · intro n
    filter_upwards [hc n] with i hc'
    refine (rk_mono ?_).trans hc'
    erw [tie_eq (single i)]
    exact inf_le_left
  · filter_upwards [he] with i hi
    exact tie_le lib (single i) hi fun a => (lift q k g _ (u i a) (j i)).property

end Shadow

public theorem Shadow.globe {f} {q : Quote S Y} {k} {g : X.Emb Z} {r : D → Row S Z} {d}
    (h : Shadow f q k g r d) (lib : ∀ w, (B.lib S).Strong w) :
    Globe (fun i => behind (r i) g) f :=
  ⟨_, fun _ => ⟨⟨h.rich, h.supple_cone lib⟩, h.refines⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Legation

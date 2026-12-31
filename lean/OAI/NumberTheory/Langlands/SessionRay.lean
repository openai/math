module

public import OAI.NumberTheory.Langlands.GradingCutMap
public import OAI.NumberTheory.Langlands.SessionMove
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.ScoreCAT

/-! Acting on macroscopic flags levelwise. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands

variable {τ : Type*} {U : UFrame τ}

namespace Score2

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Levels up to choice on the boundary. -/
structure Edges (F : Score2 L) (a : ℝ → L) : Prop where
  upper t : a t ≤ F.ge t
  lower {s t : ℝ} : s < t → F.ge t ≤ a s

theorem Edges.ge_eq {F : Score2 L} {a} (h : F.Edges a) (t : ℝ) :
    F.ge t = ⨅ s, ⨅ (_ : s < t), a s := by
  refine le_antisymm (le_iInf₂ fun _ hlt => h.lower hlt) ?_
  rw [F.ge_eq t]
  exact iInf₂_mono fun _ _ => h.upper _

theorem Edges.unique {F G : Score2 L} {a} (hf : F.Edges a) (hg : G.Edges a) :
    F = G := by ext t; rw [hf.ge_eq, hg.ge_eq]

end Score2

variable {X Y : CutSeq U}

theorem RankLimit.Rep.edges {f} {F : Score2 X.lat} {a : ℝ → X.lat}
    (hf : X.lim.Rep f F) (h : ∀ t, X.lim (fun i => (f i).ge t) = a t) :
    F.Edges a where
  upper t := (h t).symm.le.trans (hf.hasScore.upper t)
  lower hlt := (F.ge_le_gt hlt).trans ((hf.hasScore.lower _).trans (h _).le)

namespace CutSeq

/-- Ray given by a map. -/
def Map.ray (f : Map X Y) : Ray X Y := ⟨f.micro⟩

theorem Map.sound (f : Map X Y) : f.ray.Sound := by
  have hg F : ∀ t, (f.ray F).ge t = f.map (F.ge t) :=
    Classical.epsilon_spec (p := fun G : Score2 Y.lat => ∀ t, G.ge t = f.map (F.ge t))
      ⟨f.map.mapScore2 F,fun _ => rfl⟩
  have he F : f.ray F = f.map.mapScore2 F := by ext t; exact hg F t
  refine ⟨f.map_lim, f.map.monotone, f.rk_map, f.map.map_top, f.map.map_bot, hg, ⟨?_,?_⟩, ?_, ?_⟩
  · intro x y; rw [he, he]
    simpa using f.map.dist_le x y
  · intro a x; rw [he, he, Score2.dilate_eq, Score2.dilate_eq, RankMono.mapScore2_scale]
  · rw [he, RankMono.mapScore2_zero]
  · intro x
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [he, ← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq]
    simpa using f.map.pair_self x

/-- Rank metric on limiting cuts. -/
abbrev latMetric (X : CutSeq U) := Ranked.metricSpace X.lat

namespace Ray

variable {r : Ray X Y}

theorem Sound.edges (h : r.Sound) {F : Score2 X.lat} {a : ℝ → X.lat}
    (ha : F.Edges a) {b} (hb : ∀ t, r.cut (a t) = b t) :
    (r F).Edges b where
  upper t := by rw [← hb, h.ge]; exact h.monotone (ha.upper t)
  lower hlt := by rw [← hb, h.ge]; exact h.monotone (ha.lower hlt)

def Sound.rankMono (h : r.Sound) : RankMono X.lat Y.lat where
  toFun := r.cut
  monotone := h.monotone
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := (h.rk x).trans (one_mul _).symm
  map_top := h.top
  map_bot := h.bot

theorem Sound.rdist_le (h : r.Sound) (a b) : rdist (r.cut a) (r.cut b) ≤ rdist a b :=
  (h.rankMono.rdist_le a b).trans (one_mul _).le

theorem Sound.continuous_cut (h : r.Sound) :
    letI := Ranked.metricSpace X.lat
    letI := Ranked.metricSpace Y.lat
    Continuous r.cut := by
  let := X.latMetric
  let := Y.latMetric
  suffices LipschitzWith 1 r.cut from this.continuous
  exact LipschitzWith.of_dist_le_mul fun a b => (h.rdist_le a b).trans (one_mul _).ge

theorem Sound.rigid_of_inverse {s : Ray Y X} (h : r.Sound) (k : s.Sound)
    (hs : ∀ a, s.cut (r.cut a) = a) (hr : ∀ b, r.cut (s.cut b) = b) :
    r.Rigid := by
  let e : X.lat ≃o Y.lat :=
    { toFun := r.cut
      invFun := s.cut
      left_inv := hs
      right_inv := hr
      map_rel_iff' := fun {a b} => ⟨fun hab =>
        (hs a).ge.trans ((k.monotone hab).trans (hs b).le), fun h' => h.monotone h'⟩ }
  refine ⟨h, map_sup e, map_inf e, Isometry.of_dist_eq fun x y => ?_⟩
  have he z : s (r z) = z := by ext; rw [k.ge,h.ge,hs]
  apply le_antisymm (h.contraction.dist_le x y)
  calc
    dist x y = dist (s (r x)) (s (r y)) := by rw [he, he]
    _ ≤ _ := k.contraction.dist_le ..


theorem Rigid.rdist_eq (h : r.Rigid) (a b) :
    rdist (r.cut a) (r.cut b) = rdist a b := by
  simp only [rdist, gap, ← h.inf, h.rk]

/-- Identity ray. -/
def stays (X : CutSeq U) : Ray X X := ⟨fun _ => id⟩

theorem stays_sound (X : CutSeq U) : (stays X).Sound :=
  let f : Map X X := ⟨fun _ => id, .of_forall fun _ => monotone_id, fun _ => rfl, rfl⟩
  f.sound

@[simp] theorem stays_cut (a) : (stays X).cut a = a := X.lim_repr a

@[simp] theorem stays_act (a) : stays X a = a := by ext; rw [(stays_sound X).ge, stays_cut]

end Ray

theorem rdist_lim_le (X : CutSeq U) {x y : X.Sec} {ε : ℝ}
    (h : ∀ᶠ i in U.f, rdist (x i) (y i) ≤ ε) :
    rdist (X.lim x) (X.lim y) ≤ ε :=
  le_of_tendsto (X.tendsto_rdist x y) h

end CutSeq
end OAI.NumberTheory.Langlands

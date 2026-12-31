module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Probe kits

We combine two independent families of probes for peak stages.
The kit is a Crew for each layer; we ask for functoriality (simulation)
and compatibility with the portal (extending unary stages).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Filter

namespace Fan

variable (f : Fan S)

/-- A kit of probes, one crew for each positive-level layer. -/
abbrev Kit := (O : Layer S) → 0 < (O.level:ℕ∞) → Crew (f.baseJob O)

variable {O O' : Layer S} {T : Trait S}

/-- Map induced by a layer change. -/
abbrev changeLayer (a : O.Map O') : (f.baseJob O).space ⟶ (f.baseJob O').space :=
  prod.map a.map (𝟙 _)

/-- The product portal. -/
abbrev portal (M : Model O T) : (f.baseJob O).Lift :=
  ⟨M.space ×ₛ f.land, prod.map M.map (𝟙 _)⟩

lemma change_id : f.changeLayer (.refl O) = 𝟙 _ := rfl

lemma change_t (a : O.Map O') (ha : a.e = 1) :
    f.changeLayer a ≫ (f.baseJob O').t = (f.baseJob O).t := by
  refine Space.hom_ext (fun _ x => ?_)
  change O'.t.app (a.map.app x.1) = _
  erw [a.t, ha, R.ram_one]
  rfl

namespace Kit

variable {f} (K : f.Kit)

structure Works (T : Trait S) (N : Precision S) : Prop where
  ready {O h} : O.Valid → (K O h).Ready
  sim {O O' h h'} : O.Valid → O'.Valid → (a : O.Map O') → a.e = 1 →
    (K O h).Sim (K O' h') (f.changeLayer a)
  portal {O h} (M : Model O T) : M.Nice → M.Loose N →
    (f.portal M).Noble → (K O h).Aloft (f.portal M)

variable {h : 0 < (O.level:ℕ∞)}

abbrev Takes (P : Needle O h T f) :=
  (K O h).Aloft P.lift

/-- At sufficiently high probe precision, lifting makes each
probe into a Test. -/
def Tested (P : Needle O h T f) : Prop :=
  ∀ᶠ r in atTop, ∀ Q ∈ (K O h).probes P.lift r,
    ∀ d, d ≫ P.lift.map = Q.dst → (Q.link d).Fine → P.farm.Test (Q.link d)

variable (K' : f.Kit)

def mix : f.Kit := fun O h =>
  ⟨fun Y r => (K O h).probes Y r ++ (K' O h).probes Y r⟩

lemma aloft_mix {Y : (f.baseJob O).Lift} :
    ((K.mix K') O h).Aloft Y ↔ (K O h).Aloft Y ∧ (K' O h).Aloft Y := by
  constructor
  · intro t
    exact ⟨⟨t.toNoble, t.lifts.mono fun _ g Q hq => g Q (List.mem_append_left _ hq)⟩,
      ⟨t.toNoble, t.lifts.mono fun _ g Q hq => g Q (List.mem_append_right _ hq)⟩⟩
  · rintro ⟨a, b⟩
    refine ⟨a.toNoble, ?_⟩
    filter_upwards [a.lifts, b.lifts] with r ha hb Q hq
    exact (List.mem_append.mp hq).elim (ha Q) (hb Q)

variable {K K'}

lemma mix_sim {h' : 0 < (O'.level:ℕ∞)} {g}
    (a : (K O h).Sim (K O' h') g)
    (b : (K' O h).Sim (K' O' h') g) :
    ((K.mix K') O h).Sim ((K.mix K') O' h') g := by
  intro Y' hy'
  filter_upwards [a hy', b hy'] with r ha hb Y hy j hj
  filter_upwards [ha hy hj, hb hy hj] with r' ha' hb' Q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact (ha' Q hq).imp_left fun ⟨Q', m, t⟩ => ⟨Q', List.mem_append_left _ m, t⟩
  · exact (hb' Q hq).imp_left fun ⟨Q', m, t⟩ => ⟨Q', List.mem_append_right _ m, t⟩

lemma Works.mix {N : Precision S} (a : K.Works T N) (b : K'.Works T N) :
    (K.mix K').Works T N where
  ready {O h} v := by
    have ca := a.ready (h := h) v
    have cb := b.ready (h := h) v
    refine ⟨ca.toClean, ?_, mix_sim ca.sim cb.sim⟩
    intro Y hy
    filter_upwards [ca.fine hy, cb.fine hy] with r ha hb Q hq
    exact (List.mem_append.mp hq).elim (ha Q) (hb Q)
  sim v v' i hi := mix_sim (a.sim v v' i hi) (b.sim v v' i hi)
  portal M x y z := (aloft_mix ..).mpr ⟨a.portal M x y z, b.portal M x y z⟩

lemma Tested.mix {P : Needle O h T f} (a : K.Tested P) (b : K'.Tested P) :
    (K.mix K').Tested P := by
  filter_upwards [a, b] with r ha hb Q hq
  exact (List.mem_append.mp hq).elim (ha Q) (hb Q)

lemma Works.control [LiftAPI R.toGround] {N : Precision S} (a : K.Works T N)
    (ho : O.Valid) {P : Needle O h T f} (b : K.Takes P) (c : K.Tested P) :
    Control P.farm.Test (fun Z => (K O h).Aloft (P.lift.trans Z)) :=
  (a.ready ho).controls b c

/-- Contributions needed from the second (radial) family. -/
structure RadialGoals (K : f.Kit) (T : Trait S) (N : Precision S) : Prop extends
  K.Works T N where
  radial {O : Layer S} {h : 0 < (O.level:ℕ∞)} (P : Needle O h T f) : O.Valid → P.farm.Climate → K.Takes P →
    K.Tested P ∧ P.Rounded ∧ P.Radial

end Kit
end Fan

class RadialAPI (S : Shape R) : Prop where
  kit (T : Trait S) (N : Precision S) (f : Fan S) : ∃ K : f.Kit, K.RadialGoals T N

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

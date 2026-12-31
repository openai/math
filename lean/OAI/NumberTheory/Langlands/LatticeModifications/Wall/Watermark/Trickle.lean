module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Flow.Stampede
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WatermarkStamp

/-!
# A fount below plain level

For the fixed reference model, lower the atlas level if needed and obtain
a single space with a single finitely generated ideal. Along any sufficiently
high rig, a canopy-touch admits a lift to that space with ideal
order controlled by (in fact proportional to) the well fee. Crucially the
ideal data are uniform across ordnances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open _root_.CategoryTheory Ordnance Store Layer

/-- Space and ideal over the plain layer, cut between the canopy through
time zero and time zero. -/
structure Trickle (b : Badge S R.home) (l : ℕ) where
  space : Space R.k
  map : space ⟶ (plain S l).space
  charted : Charted space
  i : QIdeal space
  fg : i.FG
  rate : ℝ
  pos : 0 < rate
  off : i.vanishing ⊆ ptMap map ⁻¹' ((plain S l).param 0).sec.zeroSet
  through : ptMap map ⁻¹' (((plain S l).param 0).sec.zeroSet ∩
      ptMap (plain S l).base ⁻¹' b.shade l) ⊆ i.vanishing

variable {s : Store S} {X : A.Rig} {b : Badge S R.home} {l : ℕ}

def Trickle.Matches (t : Trickle b l) (d : VDivR X.farm.param) : Prop :=
  ∃ le : l ≤ X.O.level, ∀ v : X.farm.param.Touch,
    ∃ u : t.space v.A.R,
      t.map.app u = (X.O.forgetPlain le).map.app (X.M.map.app v.x) ∧
      v.A.vIdeal (t.i.val u) = t.rate * v.eval d

variable {d e : VDivR X.farm.param} {w : Rate S}

lemma agree [PlateauAPI R] (q : Flow A) (sp : Springboard S) (hs : s.Open b)
    (t : s.Tether X e)
    (h : Printed w X d (A.reservoirBasin b.coast)) (v : X.farm.param.Touch) :
    v.eval d = v.eval e := by
  obtain ⟨g,p⟩ := h.through (g := b) rfl
  by_cases hv : v.center ∈ X.arbor b
  · obtain ⟨_,_,_,act⟩ := q.lights
    have cl : IsClosed { f : VDivR X.farm.param → ℝ | f d = f e } :=
      isClosed_eq (continuous_apply d) (continuous_apply e)
    refine mul_left_cancel₀ A.positive.ne'
      (closure_minimal ?_ cl
        (g.reflect act v hv))
    rintro _ ⟨x,i,rfl⟩
    exact (h.read q.keys act x i).trans (t.read sp hs act x i).symm
  rw [p.vanish v hv,t.vanish hs v hv]

set_option backward.isDefEq.respectTransparency.types false in
lemma from_store {r} (hs : s.Keeps b r) {i c} (stamp : s.Stamp b i c)
    (le : l ≤ s.l) (hb : b.Settled l) :
    ∃ t : Trickle b l,
      ∀ {A : Ordnance S} {X : A.Rig} {d e : VDivR X.farm.param},
        s.Tether X e → (∀ v : X.farm.param.Touch, v.eval d = v.eval e) → t.Matches d := by
  let f := (plain S s.l).forgetPlain le
  let g := s.M.map ≫ f.map
  have z : ptMap g ⁻¹' ((plain S l).param 0).sec.zeroSet =
      s.M.farm.param.sec.zeroSet := by
    rw [← QC.Sec.zeroSet_pull]
    rfl
  have eq : ptMap g ⁻¹' ptMap (plain S l).base ⁻¹' b.shade l = s.locus b := by
    have en := ENat.natCast_le_natCast.mpr le
    have m : g ≫ (plain S l).base = (s.M.map ≫ (plain S s.l).base) ≫ S.forget en := rfl
    ext p
    simp only [Store.locus, Set.mem_preimage]
    erw [← ptMap_comp,m,ptMap_comp,ptMap_comp,← Set.mem_preimage,hb]
  let t : Trickle b l :=
    ⟨_,g,hs.charted,i,stamp.fg,c,stamp.pos,by rw [z]; exact stamp.off, by
      rw [Set.preimage_inter,z,eq]; exact stamp.through⟩
  refine ⟨t,?_⟩
  intro A X d e h eqv
  refine ⟨le.trans h.le, fun v => ⟨h.map.app v.x,?_,?_⟩⟩
  · have comm : h.map ≫ g = X.M.map ≫ (X.O.forgetPlain (le.trans h.le)).map := by
      dsimp [g]
      rw [← Category.assoc,h.over,Category.assoc,
        ← (X.O.forgetPlain h.le).trans_forgetPlain rfl le]
      rfl
    exact congrArg (fun a => a.app v.x) comm
  · have hx : s.M.farm.param.val (h.map.app v.x) ≠ 0 := by rw [h.time]; exact v.hx
    rw [eqv]
    exact (stamp.eval _ _ hx).trans
      (congrArg (c * ·) (h.eval v.A v.x v.hx hx).symm)

def Streams (t : Trickle b l) : Prop :=
  ∀ {A : Ordnance S}, Flow A → ∀ᶠ X : A.Rig in atTop,
    ∀ {w d}, Printed w X d (A.reservoirBasin b.coast) → t.Matches d

lemma streams [BuildAPI R] [AxleLaw S] [PlumbAxleLaw S] [ScreenAPI R] [ArmAPI R]
    [AnchorAPI R.k] [PlateauAPI R]
    (k : Keys S) {F} {C : Scene S F} {t} (act : A.Active C t) (sp : Springboard S) (tall : Tall S) (re : Reusable S)
    (rich : ∀ᶠ m in atTop, Rich b m) (hb : b.Settled l) :
    ∃ t : Trickle b l, Streams t := by
  obtain ⟨_,⟨le,light⟩,s,_,rfl,hs⟩ :=
    (((eventually_ge_atTop l).and (bright sp rich)).and
      (keeps k sp tall re A.D (wakes act) b)).exists
  obtain ⟨_,_,stamp⟩ := hs.stamp light act
  obtain ⟨t,ht⟩ := from_store hs stamp le hb
  refine ⟨t,fun q => ?_⟩
  filter_upwards [hs.pours q.armed]
  rintro X ⟨_,_,⟨u⟩⟩ _ _ h
  exact ht u (agree q sp hs.ready u h)

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

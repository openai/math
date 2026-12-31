module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Awning
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Continuity of play in the ultraproduct -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Filter
open scoped Ultra

def Sounding (G : Ground) : Prop :=
  ∀ {X : Space G.k}, Charted X → ∀ {I : Type} (U : UFrame I)
    {A : G.Alg}, VClosed A → U.RepExact A X

variable {I : Type} {U : UFrame I}

lemma line_rep {G : Ground} {A : G.Alg}
    {x : G.line (U.up A)} {xs : I → G.line A}
    (h : U.Rep x xs) : core.proj G.p _ x = U.cls (fun i => core.proj G.p _ (xs i)) := by
  obtain ⟨t,rfl,ht⟩ := h
  refine (ConcreteCategory.congr_hom (core.map_proj G.p _) t).trans ?_
  change U.cls _ = _
  rw [U.cls_eq]
  filter_upwards [ht] with i hi
  rw [← hi]
  exact (ConcreteCategory.congr_hom (core.map_proj G.p (UFrame.proj _ i)) t).symm


variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {D : Setting R}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {r : Reading D O} {t : unitBall F.K}

namespace Deck

structure PlaySeq (U : UFrame I) (Y : Deck O σ) (r : Reading D O)
    (t : unitBall F.K) (d : I → D.Stone) where
  p : I → Pilot S F
  z : I → F.Vec σ
  x : I → Y.space F.ring
  ok : ∀ᶠ i in U.f, Y.Arrived r t (d i) (p i) (z i) (x i)

namespace PlaySeq

variable {d : I → D.Stone} {a b : PlaySeq U Y r t d}
  (M : Imprint F U) {X Z : Y.space (U.up F.ring)}

lemma tval (h : U.Rep X a.x) :
    core.proj R.p _ (Y.t.app (Y.space.map M.send X)) = M.send (U.std t) := by
  rw [Y.t.naturality]
  refine (ConcreteCategory.congr_hom (core.map_proj R.p _) _).trans ?_
  apply congrArg M.send
  refine (line_rep (h.app Y.t)).trans ?_
  change U.cls _ = U.cls _
  rw [U.cls_eq]
  filter_upwards [a.ok] with _ e using e.layer.param

lemma zval (h : U.Rep X a.x) (j : σ) :
    core.proj R.p _ (Y.vec.app (Y.space.map M.send X) j) =
      M.send (U.cls (fun i => (a.z i j : F.ring))) := by
  let m : R.meadow σ ⟶ R.line := ⟨fun v => v j,fun _ _ => rfl⟩
  rw [Y.vec.naturality]
  refine (ConcreteCategory.congr_hom (core.map_proj R.p _) _).trans ?_
  apply congrArg M.send
  refine (line_rep (h.app (Y.vec ≫ m))).trans ?_
  rw [U.cls_eq]
  filter_upwards [a.ok] with _ e using e.vec j

lemma raw (h : U.Rep X a.x) :
    U.Rep (O.base.app (Y.map.app X)) (fun i => (S.forget le_top).app (a.p i).data) := by
  refine ((h.app Y.map).app O.base).congr ?_
  filter_upwards [a.ok] with _ e using e.layer.data

structure Aligned (δ : I → ℝ) (a b : PlaySeq U Y r t d) : Prop where
  grows : Tendsto δ U.f atTop
  agree : ∀ᶠ i in U.f, Pilot.Aligned (δ i) (a.p i) (b.p i)
  close : ∀ᶠ i in U.f, ∀ j, ‖(a.z i j : F.K) - b.z i j‖ ≤ Real.exp (-δ i)

variable {δ : I → ℝ}

lemma trace (hs : Sounding R.toGround) (ho : O.Valid)
    (h : Aligned δ a b) (hx : U.Rep X a.x) (hz : U.Rep Z b.x) :
    O.space.map (U.upMap F.red) (Y.map.app X) =
      O.space.map (U.upMap F.red) (Y.map.app Z) := by
  refine ((hs ho.charted U (A := R.home) (VClosed.field R.k)).eq_iff
    ((hx.app Y.map).map F.red) ((hz.app Y.map).map F.red)).mpr ?_
  filter_upwards [a.ok,b.ok,h.agree] with i ha hb hi
  rw [ha.layer.pick,hb.layer.pick,hi.badge]


lemma equal [ChartedAPI R.k] (hs : Sounding R.toGround)
    (hm : PerfectQP (R.meadow σ)) (hy : Y.Valid) (ht : t ≠ 0)
    (h : Aligned δ a b) (hx : U.Rep X a.x) (hz : U.Rep Z b.x) :
    Y.space.map M.send X = Y.space.map M.send Z := by
  refine (hy.opens hm M.vc _ _ ?_).unique rfl (Prod.ext ?_ ?_)
  · exact (tval M hx).trans_ne (M.sees t ht)
  · refine hy.layer.hose M.vc (K := U.H R.k) M.trace M.loc (Prod.ext ?_ ?_) ?_
    · apply (ConcreteCategory.bijective_of_isIso (core.proj R.p _)).1
      exact (tval M hz).trans (tval M hx).symm
    · change O.base.app (Y.map.app _) = O.base.app (Y.map.app _)
      rw [Y.map.naturality,Y.map.naturality,O.base.naturality,O.base.naturality]
      exact (M.ink h.grows (raw hx) (raw hz) h.agree).symm
    · change O.space.map M.trace (Y.map.app _) = O.space.map M.trace (Y.map.app _)
      rw [Y.map.naturality,Y.map.naturality,← Space.map_comp,← Space.map_comp,M.square]
      exact (trace hs hy.layer h hx hz).symm
  · funext j
    symm
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p _)).1
    refine (zval M hx j).trans (Eq.trans ?_ (zval M hz j).symm)
    rw [← sub_eq_zero,← map_sub]
    exact M.dark h.grows _ (h.close.mono (fun _ hi => hi j))

end PlaySeq

variable (r t Y)

def Keeps (P : Y.space F.ring → Y.space F.ring → Prop) (δ : ℝ) : Prop :=
  ∀ p p' : Pilot S F, Pilot.Aligned δ p p' →
    ∀ d (w w' : F.Vec σ), (∀ i, ‖(w i : F.K) - w' i‖ ≤ Real.exp (-δ)) →
      ∀ x x', Y.Arrived r t d p w x → Y.Arrived r t d p' w' x' → P x x'

variable {r t Y}

variable [ChartedAPI R.k]

lemma Valid.keeps (hy : Y.Valid) (hs : Sounding R.toGround)
    (hm : PerfectQP (R.meadow σ)) (ht : t ≠ 0)
    {P : Y.space F.ring → Y.space F.ring → Prop}
    (test : ∀ (U : UFrame ℝ) (M : Imprint F U) (d) (a b : PlaySeq U Y r t d) (X Z),
      U.Rep X a.x → U.Rep Z b.x → Y.space.map M.send X = Y.space.map M.send Z →
        ∀ᶠ i in U.f, P (a.x i) (b.x i)) :
    ∀ᶠ δ in atTop, Y.Keeps r t P δ := by
  by_contra h
  choose δ hδ bad using frequently_atTop.mp (not_eventually.mp h)
  unfold Keeps at bad
  push Not at bad
  choose p p' hp d w w' hw x x' h1 h2 h3 using bad
  let U : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  obtain ⟨M⟩ := imprint_exists F U
  let a : PlaySeq U Y r t d := ⟨p,w,x,.of_forall h1⟩
  let b : PlaySeq U Y r t d := ⟨p',w',x',.of_forall h2⟩
  have ex := hs hy.charted U (A := F.ring) F.ball_vClosed
  obtain ⟨X,hX⟩ := ex.realize x
  obtain ⟨Z,hZ⟩ := ex.realize x'
  have al : PlaySeq.Aligned δ a b := ⟨(tendsto_atTop_mono hδ tendsto_id).mono_left
    (Ultrafilter.of_le _), .of_forall hp,.of_forall hw⟩
  obtain ⟨i,e⟩ := (test U M d a b X Z hX hZ (PlaySeq.equal M hs hm hy ht al hX hZ)).exists
  exact h3 _ e

lemma Valid.parks (hy : Y.Valid) (hs : Sounding R.toGround)
    (hm : PerfectQP (R.meadow σ)) (ht : t ≠ 0) :
    ∀ᶠ δ in atTop, Y.Keeps r t (fun x y => Y.space.map F.red x = Y.space.map F.red y) δ := by
  refine hy.keeps hs hm ht ?_
  intro U M _ _ _ X Z hx hz e
  refine ((hs hy.charted U (A := R.home) (VClosed.field R.k)).eq_iff
    (hx.map F.red) (hz.map F.red)).mp ?_
  rw [← M.square, Space.map_comp, Space.map_comp, e]

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

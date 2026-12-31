module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Serve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OverGeometry

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal _root_.Filter

variable {A : Ordnance S} {σ : Type} [Finite σ] {E : A.Edition σ} {j : ℕ}

open Lab

private lemma reached {τ} {P : Counter S τ} {N Z : Node R.k} (w : Window N P)
    (u : Z.Map N) {f} (a : GD.Map Z.gd w.view.gd f)
    (h : Together (a.trans w.map) u.map) (x : N.K) :
    Carries a (w.gaze.kPull x) (u.kPull x) := by
  let b : Z.Map w.view :=
    ⟨f,a,fun p j => by
      change ptMap w.f (ptMap f p) ∈ N.cap at j
      rw [← ptMap_comp,h.obj] at j
      exact u.sub j⟩
  have e : (b.trans w.gaze).Agrees u := h.transform
  exact ⟨b.sub,(b.kPull_trans _ _).symm.trans (DFunLike.congr_fun e.kPull_eq x)⟩

private lemma known [WK.StackAPI R.k] {N Z : Node R.k} (u : Z.Map N) (x : N.K) :
    u.roof.kPull x = u.kPull x := by
  apply u.roof.kEquiv.injective
  exact (u.roof.kPull_spec x).trans ((Z.fromRestrict (𝟙 _)).kPull_trans u x)

variable [ReelBase R] {H : A.Heat} {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I} {k : 1 ≤ q.l}


lemma rise [WK.StackAPI R.k] [ScanAPI R] [PlateauAPI R] [BlinkLaw R] {τ} [Finite τ]
    {d : Dial S τ} (body : A.Body) (v : d.Valid) (send : E.Sends H) (ok : E.Valid)
    {g} (into : (A.chamber d).Into E g) (mi : H.min ≤ q.l)
    (p : Scan A.D (h.layer i Unit).reed) {X : A.Cell (h.layer i Unit)}
    (s : Slice ((homeStreet A d h i Unit).win X) j) :
    ∀ᶠ Y in (overStreet E H h i k Unit).soon,
      ∃ t : Slice ((overStreet E H h i k Unit).win Y) j,
        t.k = (H.M.lug.view h i k Unit).roof.kPull s.k ∧
        Straight p p g s.tray t.tray := by
  filter_upwards [(overStreet E H h i k Unit).above X]
  rintro Y ⟨f,r⟩
  obtain ⟨-,good,-,sq,-⟩ :=
    (rise_walkway body v send into h i k mi Unit).rails.earns (i := X) (j := Y)
      ⟨f, .of_refl r,rfl⟩
  have healthy := ok.healthy body (over_ok send mi Y)
  refine ⟨⟨_,_,s.pay.carry sq good healthy⟩, rfl, f,
    ?_, ?_, good, healthy, rfl⟩
  · rw [r]; intro _ _ _ _; rfl
  · let w := (overStreet E H h i k Unit).win Y
    let u := H.M.lug.view h i k Unit
    change Carries _ _ (w.gaze.kPull (u.roof.kPull s.k))
    rw [known, ← Node.Map.kPull_trans]
    exact reached _ _ _ ((f.stay_glint r).trans (over_view Y).symm) _

omit [Finite σ] in
lemma over_cap [MarkerAPI R.p R.k R.n R.E]
    (Y : (overStreet E H h i k Unit).cells) :
    ((overStreet E H h i k Unit).win Y).view.cap ⊆
      ptMap Y.1.M.special.map ⁻¹' (h.layer i Unit).reed.heath i := by
  intro y m
  apply (Reed.Map.down (h.reed i Unit)).heath
  apply h.band_heath
  change ptMap (h.reed i Unit).openDry (ptMap Y.1.M.special.map y) ∈ _
  erw [← ptMap_comp, ← (over_view Y).obj, ptMap_comp]
  exact m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert

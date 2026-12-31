module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Glass.GlassProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OverGeometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnMap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.AnnualPrep

/-!
# Anchorage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico
variable {R : Roster} {S : Shape R} {A : Ordnance S}

lemma glint_base {r : Reed S} {X : A.Cell r.layer}
    {M : Model (.plain S r.level) A.T} (m : X.Over M) :
    m.map.special.map ≫ M.special.base =
    (X.M.special.map ≫ r.openDry) ≫ r.base := by
  ext C x : 2
  rw [comp_app,comp_app,comp_app]
  refine Eq.trans ?_ (r.dry_over _).symm
  change (Layer.plain S r.level).spBase.app (M.special.map.app _) = _
  rw [← comp_app m.map.special.map,m.map.special.over]
  exact (m.map.layer.base _).trans (S.forget_refl _)

private lemma iso (A : Ordnance S) (l : ℕ) :
    IsIso (A.trivial (.plain S l)).special.base := by
  let M := A.trivial (.plain S l)
  have : IsIso M.special.map := by
    -- pb.snd pullback along iso
    have : IsIso M.map := inferInstanceAs (IsIso (𝟙 _))
    exact (pb.isPullback M.map (Layer.plain S l).spIncl).isIso_snd_of_isIso
  change IsIso (M.special.map ≫ (Layer.plain S l).spBase)
  infer_instance

variable [ReelBase R] {r : Eon} {a : ℕ} (hi : r.Valid S a) (i : R.I)

lemma atHome [ScanAPI R] {τ} (d : Dial S τ)
    (b : A.Body) (plain : (Layer.plain S r.l).Valid) (le : A.floor ≤ r.l) :
    ∃ G : Glass hi i (A.trivial (.plain S r.l)) (hi.node i Unit),
      G.view = .refl _ ∧ G.Undergoes (homeStreet A d hi i Unit) := by
  let M := A.trivial (.plain S r.l)
  let s := hi.reed i Unit
  have : IsIso M.special.base := iso A r.l
  let w : s.Y ⟶ M.special.space := s.base ≫ (asIso M.special.base).inv
  have square : w ≫ M.special.base = s.base :=
    (Category.assoc ..).trans (by erw [(asIso M.special.base).inv_hom_id]; exact Category.comp_id _)
  have e : s.act.Equivariant M.special.act w :=
    M.special.equivariant_base.cancel
      (fun {_} => ((Space.isIso_iff_bijective _).mp this _).1)
      (by rw [square]; exact s.e)
  have sq := (e.together_trans M.special.equivariant_base).trans
    ((e.trans M.special.equivariant_base).together s.e square)
  obtain ⟨n,l⟩ := b.root _ plain
  obtain ⟨X,⟨m⟩⟩ := Cell.exists_over b (holds hi le i Unit) le_rfl n.toPolarized l
  refine ⟨⟨.refl _, (by exact Node.Map.strict_refl), _, e.map, sq⟩, rfl, fun _ => rfl, X, m.map, m.unit,
    m.equivariant, ?_, fun _ f => f.stay_glint⟩
  let x := X.M.special.equivariant
  refine ((x.together_trans s.openDry_equivariant).post e.map).trans ?_
  refine ((x.trans s.openDry_equivariant).together_trans e).trans ?_
  exact Reframe.Equivariant.together _ m.map.special.equivariant
    ((cancel_mono M.special.base).mp
      ((Category.assoc ..).trans
        ((congrArg (_ ≫ ·) square).trans (glint_base m).symm)))

variable (H : A.Heat) (k : 1 ≤ r.l)

def windowGlass : Glass hi i (H.M.atop k) (H.M.lug.node hi i k Unit) where
  view := H.M.lug.view ..
  strict := H.M.lug.view_strict ..
  w := H.M.anchor (hi.reed i Unit) k
  map := (H.M.anchor_equivariant _ k).map
  square := by
    let s := hi.reed i Unit
    let f := H.M.anchor_equivariant s k
    let g := (H.M.lug.twist s k).equivariant
    let v := (H.M.atop k).special.equivariant_base
    refine (f.together_trans v).trans ?_
    refine Together.trans ?_ (g.together_trans s.e).symm
    exact Reframe.Equivariant.together _ _ (H.M.anchor_base ..)

lemma upstairs [ScanAPI R] {τ} (E : A.Edition τ)
    (b : A.Body) (hv : H.Valid)
    (pol : (H.M.atop k).Polarized) (ls : (H.M.atop k).Loose A.N)
    (le : A.floor ≤ r.l) :
    (windowGlass hi i H k).Undergoes (overStreet E H hi i k Unit) := by
  obtain ⟨X,⟨m⟩⟩ := Cell.exists_over b (holds hi le i Unit) le_rfl pol ls
  let m' : X.Over H.M :=
    ⟨m.map.trans (H.M.stem k), by
      change m.map.layer.e * 1 = 1
      rw [mul_one,m.unit],
      m.equivariant.trans (H.M.reindex_equivariant _ _)⟩
  let j : (overStreet E H hi i k Unit).cells := ⟨X,m'⟩
  refine ⟨fun x => (over_view x).obj, j, m.map, m.unit, m.equivariant, ?_,
    fun y => over_stay (X := j) (Y := y) b hv⟩
  let s := hi.reed i Unit
  let f := m'.projToTwist_equivariant s (.down _) k
  refine (f.together_trans (H.M.anchor_equivariant s k)).trans ?_
  refine Reframe.Equivariant.together _ m.map.special.equivariant ?_
  apply (H.M.stem_pullback k).hom_ext
  · rw [Category.assoc,H.M.anchor_stem]
    rfl
  · rw [Category.assoc,H.M.anchor_base]
    exact (glint_base m).symm

lemma seam (D : Drape H.M) :
    (spooled D k).pull (windowGlass hi i H k).map = D.seam hi i k Unit :=
  Reframe.Equivariant.pull_stamp
    (H.M.anchor_equivariant (hi.reed i Unit) k)
    (H.M.stem k).special.equivariant
    (H.M.lug.twist_equivariant k) D.stamp (H.M.anchor_stem ..)
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

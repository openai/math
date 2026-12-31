module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Geo

/-!
To compare two ways of carrying a term through a lens, focus just on the
resulting map of special fibers, as far down as the layer of that term.
Require compatibility with an actual map to the special port of the lens,
and compatibility of picked branches.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Shape Lamp Canal

variable {A : Ordnance S} {m n : ℕ} {t : Trait T}
  {M : Model (.plain S m) A.T} {U : Space R.k} {src : U ⟶ M.space}
  {P : Arch M (.plain T n) t src} {dot : Bows S T}
  {X : Space R.k} {G : GD X} {Y : A.Rig} {ω : X ⟶ Y.M.special.space}
  {O : Layer T} {p : Scan A.D O.reed}

section
variable {s : Trait S} {L : Layer S} {M : Model L s} {src : U ⟶ M.space}
  {N : Model O t} (Q : Portico M N src)

abbrev raw := Q.sp ≫ N.special.base
abbrev rawMap := Q.spMap.trans N.special.baseMap

lemma raw_actor {C} (a : (M.foyer src).arr C) :
    ((rawMap Q).arr.app a).actor = (Q.spMap.arr.app a).actor :=
  Actor.lower_refl _

/-- Inspectors maintaining their badge match when transferred across a
foyer arrow over an identity. -/
def Swivel (dot : Bows S T) :=
  ∀ {C} (a : (M.foyer src).arr C), a.val.actor = 1 →
  ∀ i j, Meets dot i j → ∃ b : T.Actor ⊤ C, ∃ hb : b.Fits 0,
    Actor.lower le_top b = ((rawMap Q).arr.app a).actor ∧
    Meets dot i (hb.actInspector j)

end

structure Relief (P : Arch M (.plain T n) t src) (dot : Bows S T)
    (anchor : GD.Map G Y.M.special.gd ω) (p : Scan A.D O.reed)
    {w : X ⟶ M.port src} {h : X ⟶ O.sp}
    (δ : GD.Map G (M.foyer src) w)
    (g : GD.Map G O.spAct.gd h) : Prop where
  back : ∃ f : Y.M.Map M, f.layer.e = 1 ∧
    Together (δ.trans (M.special.gd.restrictMap (M.gate src)))
      (anchor.trans f.special.gdMap)
  low : (O.level : ℕ∞) ≤ n
  base {C} (x : X C) :
    O.spBase.app (h.app x) = (T.forget low).app ((raw P).app (w.app x))
  actor {C} (a : G.arr C) :
    (g.arr.app a).actor = Actor.lower low ((rawMap P).arr.app (δ.arr.app a)).actor
  bows ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
      (x : X (CommAlgCat.of R.k K)) (i j d) :
    Meets dot i j → Y.M.special.map.app (ω.app x) = Y.r.pick i d →
    faces P.recipient (P.sp.app (w.app x)) j →
    h.app x = p.pick j d

structure Backlit (A : Ordnance S) {M : Model (.plain S m) A.T} {src : U ⟶ M.space}
    (P : Arch M (.plain T n) t src) (dot : Bows S T) : Prop where
  uniq {Y : A.Rig} {a b : Y.M.Map M} : a.layer = b.layer → a = b
  body : A.Body
  runs : ∃ c, Runs c P ∧ Paired c dot
  swivel : Swivel P dot

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert

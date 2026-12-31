module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Ticketry
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-! Bonus endorsement: lifted quiver arms. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open PIT Emission Supply Filter Bonus
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  [Serre.Available.{0}] (P : Port K T) (m : Seal.Mode)

abbrev book : Folio P.M Idle P.F :=
  ⟨P.bill.edict,P.bill.reader,P.H,P.bill.stamp⟩

abbrev house := (book P).V P.F.cone m

abbrev page (x : P.V) : house P m := (book P).X _ _ (P.key x)

abbrev here {x y} (f : P.Old x y) : Mor (page P m x) (page P m y) :=
  (book P).line _ _ (P.horizon f)

abbrev put (x : P.V) (a : (book P).thread) : P.V := P.H.attach x a

abbrev unguarded : P.H.Open := rfl

/-- Bonus edge with installation of a thread, by yearwise
`Car.whiskR`. -/
def putEdge {x y} (f : P.Edge x y) (a : (book P).thread) :
    P.Edge (put P x a) (put P y a) where
  shoot := f.shoot.spectate a.1
  width := f.width
  supports := f.supports.mono fun i t => by
    -- as for `Open.spectate`
    let s := (P.M.bench i).s
    exact (s.supports_passive _ _).seq
      (((t.wl _).seq (s.supports_passive _ _)).seq (s.supports_passive _ _))

abbrev putOld {x y} (f : P.Old x y) (a : (book P).thread) :
    P.Old (put P x a) (put P y a) :=
  (unguarded P).spectate f a.1

omit [Serre.Available] in
lemma spectate_seq {M : Machine I} {x y z : Grain M.N}
    (f : Shoot M x y) (g : Shoot M y z) (a : ∀ i, M.N i) :
    (f.seq g).spectate a = (f.spectate a).seq (g.spectate a) := by
  funext i
  apply Car.whiskR_thenTo (a i) (f.val i) (g.val i)

lemma put_seq {x y z} (f : P.Edge x y) (d : P.Old y z) (n : P.Old x z)
    (e : n.shoot = f.shoot.seq d.shoot) (a) :
    (putOld P n a).shoot = (putEdge P f a).shoot.seq (putOld P d a).shoot := by
  change n.shoot.spectate a.val = _
  erw [e,spectate_seq]
  rfl

abbrev Payment : Type :=
  ∀ {x y}, P.Edge x y → Mor (page P m x) (page P m y)

/-- Recognition of compatible bonus settlement at given mode. -/
structure Legal (pay : Payment P m) : Prop where
  old {x y} (d : P.Old x y) (d' : P.Edge x y) :
    d'.shoot = d.shoot → pay d' = here P m d
  post {x y z} (f : P.Edge x y) (d : P.Old y z) (n : P.Old x z) :
    n.shoot = f.shoot.seq d.shoot → pay f ≫ₐ here P m d = here P m n
  denom {x y} (f : P.Edge x y) :
    ∃ (z : P.V) (d : P.Old y z) (n : P.Old x z),
      (here P m d).IsIso ∧ n.shoot = f.shoot.seq d.shoot

open _root_.CategoryTheory in
lemma legal {pay : Payment P m} {e : P.Extension} (h : e.Accounted)
    (old : ∀ {x y} (d : P.Old x y) (d' : P.Edge x y),
      d'.shoot = d.shoot → pay d' = here P m d)
    (comp : ∀ {x y z} (f : P.Edge x y) (g : P.Edge y z) (w : P.Edge x z),
      P.Same w.shoot (f.shoot.seq g.shoot) → pay w = pay f ≫ₐ pay g)
    (align : ∀ {x y z} (f : P.Edge x y) (d : P.Old y z) (n : P.Old x z),
      IsIso (P.old d) →
      e.bonus f ≫ P.old d = P.old n →
      (here P m d).IsIso) :
    Legal P m pay := by
  refine ⟨old, ?_, ?_⟩
  · intro x y z f d n same
    obtain ⟨d',hd⟩ := h.enlarge d
    obtain ⟨n',hn⟩ := h.enlarge n
    rw [← old d d' hd, ← old n n' hn]
    symm
    apply comp
    rw [hd,hn,same]
    exact .of_forall fun _ => rfl
  · intro x y f
    obtain ⟨z,d,n,id,en,eqn⟩ := h.denom f
    exact ⟨z,d,n,align f d n id eqn,en⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke

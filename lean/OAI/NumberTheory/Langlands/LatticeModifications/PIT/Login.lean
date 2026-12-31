module

public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider

/-!
# Sheet-wise login across two valuations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory
open scoped Ac

variable {I D E ι κ : Type} {M : Machine I} {R : M.Revision}

/-- Reading data at a single station; `pass` describes a domain of arrows. -/
structure Gantry (M : Machine I) (D ι : Type) where
  st : Station I
  head : Heading D ι
  reader : Reader M D
  pass (p q : Sheet M.N D) : MX M p.box q.box → Prop

@[instance_reducible]
def Playbill.gantry (B : Playbill M D ι)
    (pass : ∀ p q : Sheet M.N D, MX M p.box q.box → Prop) : Gantry M D ι :=
  ⟨B.edict.st, B.edict.head, B.reader, pass⟩

abbrev Playbill.openGate (B : Playbill M D ι) := B.gantry (fun _ _ _ => True)

abbrev Playbill.booth (B : Playbill M D ι) (o : Office M D) :=
  B.gantry ((o.lease B.edict.st).pass false)

abbrev Gantry.valuable (g : Gantry M D ι) (p) :=
  Valuable (M := M) g.st g.head p

variable [AddCommGroup D] [AddCommGroup E] (g : Gantry M D ι) (h : Gantry (M.revise R) E κ)
    (φ : D →+ E)

structure Visit (p : Sheet M.N D) (q : Sheet M.N E) : Prop where
  left : g.valuable p
  right : h.valuable q
  rename : p.relabel φ = q

structure Login where
  af : AF g.reader.heart.C h.reader.heart.C
  scales : af.Scales 1
  iso {p q} : Visit g h φ p q → IsoA (h.reader.obj q) (af (g.reader.obj p))
  sync {p q p' q'} (a : Visit g h φ p q) (b : Visit g h φ p' q')
      {f : MX M p.box p'.box} {f'} :
    MX.TwinAt (R := R) g.st f f' → g.pass p p' f →
      h.pass q q' f' ∧
      h.reader.map q q' f' ≫ₐ (iso b).hom = (iso a).hom ≫ₐ af.map (g.reader.map p p' f)

variable {T : Type} [SmallCategory T]

/-- Ready for login: the old ruler runs, and all live arrows pass. -/
structure Abacus.Alert (a : Abacus M D T) (B : Playbill M D ι)
    (pass : ∀ p q : Sheet M.N D, MX M p.box q.box → Prop) : Prop
    extends a.Loaded B (.id _) where
  nav (x) {t u} (f : t ⟶ u) : (a.roll B).live x t → (a.roll B).live x u →
    pass (a.plate B x t) (a.plate B x u) (a.nav B x f)
  stroke {x y} (e : B.seeds.edge x y) (t) : (a.roll B).live x t → (a.roll B).live y t →
    pass (a.plate B x t) (a.plate B y t) (a.stroke B e t)


def Playbill.Awake (B : Playbill M D ι)
    (pass : ∀ p q : Sheet M.N D, MX M p.box q.box → Prop) :=
  ∀ {T : Type} [SmallCategory T] (a : Abacus M D T),
    a.Loaded B (.id _) → a.Alert B pass

theorem Playbill.awake (B : Playbill M D ι) :
    B.Awake (fun _ _ _ => True) :=
  fun _ l => ⟨l,fun _ _ _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩

theorem Playbill.Sent.awake [SwitchgearAPI] [Serre.Available.{0}]
    {B : Playbill M D ι} {o L n} (v : B.Sent o)
    (e : B.Exterior) (p : B.Production L n) :
    B.Awake ((o.lease B.edict.st).pass false) := by
  intro _ _ _ l
  have z := SwitchgearAPI.leased v e p l.runs l.placed.choose_spec
  exact ⟨l,z.nav,z.stroke⟩

structure Welcome (B : Playbill M D ι) (C : Playbill (M.revise R) E κ)
    (φ : D →+ E) where
  src : ∀ p q : Sheet M.N D, MX M p.box q.box → Prop
  tgt : ∀ p q : Sheet M.N E, MX (M.revise R) p.box q.box → Prop
  login : Login (B.gantry src) (C.gantry tgt) φ
  old : 0 ≤ B.edict.st.pad
  new : 0 ≤ C.edict.st.pad
  live : ∀ w d, B.edict.head.live w d → C.edict.head.live w (φ d)
  awake : B.Awake src


namespace Welcome

variable {B : Playbill M D ι} {C : Playbill (M.revise R) E κ} {φ}
    (w : Welcome B C φ)
    {f : B.seeds.Map C.seeds} {a : Abacus M D T} {b : Abacus (M.revise R) E T}
    (s : Slider B C φ f a b)
    (hb : B.edict.Basic) (hc : C.edict.Basic)
    (k : a.Loaded B (.id _)) (l : b.Loaded C f)

include s hb hc k l

lemma plate {x t} (u : (a.roll B).live x t) :
    Visit (B.gantry w.src) (C.gantry w.tgt) φ (a.plate B x t) (b.plate C (f.obj x) t) where
  left := (k.lit (x := x) u).valuable w.old hb.heading
  right := (l.lit (s.live w.live u)).valuable w.new hc.heading
  rename := s.plate x t

def toIso {A : Ac} {x y : A} (e : IsoA x y) : x ≅ y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

def slides (s : Slider B C φ f a b) (hb : B.edict.Basic) (hc : C.edict.Basic)
    (k : a.Loaded B (.id _)) (l : b.Loaded C f) :
    ((b.roll C).pre f).Match ((a.roll B).post w.login.af.inRoll) where
  live := s.live w.live
  iso _ _ u := toIso (w.login.iso (w.plate s hb hc k l u))
  test x _ _ d u v := (w.login.sync _ _ (s.nav k x d) ((w.awake a k).nav x d u v)).2
  edge d t u v := (w.login.sync _ _ (s.stroke k d t) ((w.awake a k).stroke d t u v)).2

end Welcome
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

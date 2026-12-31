module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Outlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Songbook

/-!
# Chord extension

From harmony on some palettes including ambient to harmony on all
earlier palettes.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Concourse
variable [VelocityKit.{0}] {W : Palace S} {x : Concourse W} {G K L : Face}
  {A : x.Spot G} {B : x.Spot K} {C : x.Spot L} {i j k : x.Pad}

variable [Serre.Available.{0}] [W.Installed]

namespace HarmonyOn

variable {V : Face → Prop} {f : Assignment x}
  (p : x.Open) (h : HarmonyOn V f) (top : V x.ambient)

include h
lemma enter (top : V x.ambient) (v : V G) (t : x.P.Thin G x.ambient) (a : x.Fits x.ambient i) :
    Echo (f (x.stop t (a.earlier t))) (f (x.stop (.self ..) a)) (x.enter G x.ambient i) := by
  have z := h.weave v top ((x.stop (.self ..) a).from_earlier t)
  exact z

lemma incl (v : V G) (c : A.Anchor i) :
    Echo (f (x.stop A.thin c.fit)) (f A) (A.incl i) := by
  have z := h.weave v v c.weaves
  exact z

variable [DayLaw]
include p top

lemma via (v : V G) {e} (u : A.Outlet i e) :
    Echo (f A) (f (x.stop (.self ..) u.fit)) e := by
  obtain ⟨j,c,s⟩ := u.via
  let := p.last_iso c
  apply (h.incl v c.toAnchor).second
  rw [s]
  exact (h.walk v A.thin c.fit (u.fit.earlier A.thin) (c.tempo.le.trans u.le)).series
    (h.enter top v _ u.fit) le_rfl

variable [Theme.GrowLaw] [BareLaw] [BookLaw] [SealLaw]

private lemma one (A : x.Spot G) :
    ∃ g : Tariff G A.venue.C,
      ∀ i e (a : A.Outlet i e), Echo g (f (x.stop (.self ..) a.fit)) e := by
  obtain ⟨j,d,b,k⟩ := p.outlet A
  have c := h.weave top top (x.stop (.self ..) b.fit).weaves
  rw [p.id] at c
  refine ⟨fun X => Film.watch (G.route x.ambient) (f (x.stop (.self ..) b.fit) (d.obj X)),?_⟩
  intro i e a
  have l := k.ge.trans a.le
  have z := (c.pulled G d).series (h.walk top (.self ..) b.fit a.fit l) A.thin.sub
  rw [p.unique (p.postwalk b a.fit l) a] at z
  exact z

theorem extend :
    ∃ g : Assignment x, Harmony g ∧ ∀ {G} (_ : V G) (A : x.Spot G), g A = f A := by
  choose g t using fun G (A : x.Spot G) => h.one p top A
  refine ⟨fun A => g _ A, ⟨?_,?_⟩,?_⟩
  · intro G K _ _ A B w
    obtain ⟨i,e,b,_⟩ := p.outlet B
    exact (t K B i e b).first (t G A i _ (p.preweave w b)) w.thin.sub
  · intro G _ r j k a b l
    obtain ⟨i,e,c,_⟩ := p.outlet (x.stop r b)
    exact (t G _ i e c).first (t G _ i _ (p.prewalk r a b l c)) le_rfl
  · intro G v A
    obtain ⟨i,e,a,_⟩ := p.outlet A
    exact (t G A i e a).forced (h.via p top v a)

end HarmonyOn
end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo

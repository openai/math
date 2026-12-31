module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Promote
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.Sprint

/-!
# Passage and promotion on decks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tender

open Filter Supply

variable {I J : Type} {U : UFrame I} {V : UFrame J} {f : Face} {d : Deck U}

lemma fast (h : d.Under f) :
    ∀ᶠ i in U.f, Fast (d.epoch.inn i) f (fun j => (d.tray j).sigils) := by
  filter_upwards [h.race_on,h.valid.race] with i a r
  refine ⟨_,_,a.2,?_⟩
  filter_upwards [r.sync] with j e
  unfold Tray.sigils lot
  rw [e.badges]

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}

lemma passage_of_feeds {X : I → WireSys B.N} {Y : J → WireSys B.N}
    {p : Purse S X} {q : Purse S Y}
    {P : (B.theme S X).Patch} {Q : (B.theme S Y).Patch}
    {k : Drop X Y} {b : U.Branch V}
    (hp : P.agenda = agendas p) (hq : Q.agenda = agendas q) (hd : d.Under f)
    (h : ∀ E : U.Epoch, ∀ᶠ i in U.f, Feeds k (b.intoAfter (E.inn i)) f p q) :
    (cable S k).Passage b d P Q := by
  intro c sc nc
  filter_upwards [fast (hd.subset sc nc), h c.epoch] with i hi g
    using sends_of_feeds hp hq g hi

variable {M N : WireSys B.N}
  {p : Purse S (fun _ : I => M)} {q : Purse S (fun _ : I => N)}

def Gives (μ : M.Spec N) (U : UFrame I) (f : Face) (p : Purse S (fun _ : I => M))
    (q : Purse S (fun _ : I => N)) :=
  ∀ A z, Rate U f A z → ∀ x, Pass p U A z x → Pass q U A z (fun i => μ.sp (x i))

variable {μ : M.Spec N}
  {P : ((B.script S M).theme I).Patch} {Q : ((B.script S N).theme I).Patch}

lemma Gives.checks (h : Gives μ U f p q)
    {w} (hw : Fast U f w) {x} (hx : Agenda.Checks (agendas p) U w x) :
    Agenda.Checks (agendas q) U w (fun i => sendPlan μ (x i)) := by
  obtain ⟨A,z,a,e⟩ := hw
  exact (checks_iff e _).mpr fun _ b c =>
    h _ _ ⟨a.sub b,c⟩ _ ((checks_iff e x).mp hx _ b c)

lemma promote_ok [M.Independent] [N.Independent]
    (hb : ∀ w, (B.lib S).Strong w)
    (hp : P.agenda = agendas p) (hq : Q.agenda = agendas q) (hs : P.scale = Q.scale)
    (hd : d.Under f)
    (h : ∀ E : U.Epoch, ∀ᶠ i in U.f, Gives μ (E.inn i) f p q)
    {x} (hx : P.OK d x) : Q.OK d (promote μ x) where
  tray := hx.tray
  scale := by rw [← hs]; exact hx.scale
  on := hx.on.mono fun _ => sendPlan_on μ hb
  checks c sc nc := by
    filter_upwards [fast (hd.subset sc nc), h c.epoch, hx.checks c sc nc] with i hi g k
    rw [hp] at k
    rw [hq]
    exact g.checks hi k

end OAI.NumberTheory.Langlands.LatticeModifications.Tender

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Exact
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootRecord

/-!
# Tight records

We strengthen the literal-tray variant of records (see `Exact`) by
requiring formal soundness year by year. This allows termwise
arguments even at non-typical years (e.g., when recasting poses to
another cabin). It entails no cost in constructing travel plots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme
open Supply Filter Travel

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {d : Deck U} {e : Deck V} {m : S.Records}

namespace Patch

structure Tight (A : S.Patch) (d : Deck U) (m : S.Records) : Prop where
  ok : A.OK d m
  tray (i) : m.tray i = d.tray i
  sound (i) : (m i).Sound

variable {A : S.Patch} {f : Face}

lemma button_sound (A : S.Patch) (v : d.Valid) (i : I) :
    (A.button d.tray i).Sound := by
  constructor
  · intro t ht s hs he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    exact congrArg (fun a => a.ticket i) (v.names ha hb he)
  · exact Script.Plan.on_repair _ _

lemma tight_button (v : d.Valid) (h : Agenda.Can A.agenda d) :
    A.Tight d (A.button d.tray) where
  ok := ok_button v h
  tray _ := rfl
  sound := button_sound A v

lemma OK.exists_tight (h : A.OK d m) (v : d.Valid) :
    ∃ n, A.Tight d n ∧ ∀ᶠ i in U.f, m i = n i := by
  classical
  let P (i) := m.tray i = d.tray i ∧ (m i).Sound
  let n : S.Records := fun i => if P i then m i else A.button d.tray i
  have f : ∀ᶠ i in U.f, m i = n i :=
    (h.tray.and (h.sound v)).mono fun _ hp => (ite_eq_left (show P _ from hp)).symm
  refine ⟨n, ⟨h.congr f, fun i => ?_, fun i => ?_⟩, f⟩
  · rw [Records.tray]
    unfold n
    split
    · exact ‹P _›.1
    · rfl
  · unfold n
    split
    · exact ‹P _›.2
    · exact button_sound A v i

lemma Tight.readyTray (h : A.Tight d m) : A.ReadyTray d m := ⟨funext h.tray,h.ok⟩

lemma Tight.pull (h : A.Tight d m) (p : V.Reindex U) (s : d.Sync p e) :
    (A.pull p).Tight e (m.pull p) :=
  let v := h.readyTray.pull p s
  ⟨v.ok,v.exactTray.atIndex,fun i => h.sound (p i)⟩

lemma Tight.pieces {K : J → Type} {W : ∀ j, UFrame (K j)}
    (h : A.Tight d m) (π : (V.bind W).Reindex U) {e : ∀ j, Deck (W j)}
    (sync : ∀ᶠ j in V.f, d.Sync (fun k => π ⟨j,k⟩) (e j)) :
    ∀ᶠ j in V.f, (A.pull fun k => π ⟨j,k⟩).Tight (e j) (m.pull fun k => π ⟨j,k⟩) :=
  (h.readyTray.pieces π sync).mono fun j v =>
    ⟨v.ok,v.exactTray.atIndex,fun i => h.sound (π ⟨j,i⟩)⟩

/-- The plot in a tempo band at f, with records tight. -/
def tightPlot (A : S.Patch) (β : TempoBand U) (f : Face) : Plot U S.Records f where
  time := β.time
  works := A.Tight
  agree := Agree

def TightFuel (A : S.Patch) (β : TempoBand U) (f : Face) : Prop :=
  ∀ d, (A.tightPlot β f).Layout d → Agenda.Can A.agenda d

variable {β : TempoBand U}

open scoped Classical in
lemma TightFuel.valid [GrowLaw] (h : A.TightFuel β f) :
    (A.tightPlot β f).Valid where
  tempo := β.valid
  mix := β.mix
  equiv := agree_equivalence
  extend hl Z hs e := by
    obtain ⟨n, g, a⟩ := GrowLaw.extend (A := A) hl.valid hl.nonempty (h _ hl) Z
      (fun x hx => ⟨(hs x hx).1, (hs x hx).2.nonempty, (hs x hx).2.works.ok.toOK⟩) e
    obtain ⟨w,p,f⟩ := g.exists_tight hl.valid
    refine ⟨_,⟨hl,p⟩,fun x hx => ?_⟩
    filter_upwards [a x hx,f] with i hi he
    simpa [Records.plan, ← he] using hi

lemma TightFuel.button (h : A.TightFuel β f) (l : (A.tightPlot β f).Layout d) :
    (A.tightPlot β f).Station d (A.button d.tray) :=
  ⟨l,tight_button l.valid (h d l)⟩

lemma tight_singleton (A : S.Patch) (f : Face) {t} (ht : β.time t) (n) :
    (A.tightPlot β f).Layout {⟨t,f,n⟩} :=
  ⟨Deck.valid_singleton _ (β.valid ht),by simpa [tightPlot] using ht,by simp,Finset.singleton_nonempty _⟩

lemma TightFuel.landing (h : A.TightFuel β f) {t} (ht : β.time t) (n) :
    (A.tightPlot β f).Apt (A.landing f t n) := by
  have k := h.button (tight_singleton A f ht n)
  have e (c : Card U) : ({c} : Deck U).tray = fun i => {c.ticket i} :=
    funext fun _ => Finset.image_singleton _ _
  rw [e] at k
  exact k

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Theme

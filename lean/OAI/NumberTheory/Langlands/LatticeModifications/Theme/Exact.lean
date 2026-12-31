module

public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.Baseline

/-!
# Exact-tray records

Wedge stations use records whose trays are *literally* the deck tray,
over every year, allowing tighter comparison of paired stations
in the mesh argument.

This condition is preserved by slicing; we can always restore it
without touching the plan (hence also without touching agree).
Here is the basic interface and the fixed-palette travel plot with
this condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme
open Supply Filter Travel

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {d : Deck U} {e : Deck V} {m : S.Records}

namespace Records

/-- Literal trays. -/
def ExactTray (m : S.Records) (d : Deck U) : Prop := m.tray = d.tray

/-- Restore exact trays, irrespective of eligibility. -/
def tight (m : S.Records) (d : Deck U) : S.Records :=
  fun i => ⟨d.tray i, (m i).plan, (m i).scale⟩

lemma tight_exactTray (m : S.Records) (d : Deck U) : (m.tight d).ExactTray d := rfl

lemma ExactTray.atIndex (h : m.ExactTray d) (i) : m.tray i = d.tray i := congrFun h i

lemma ExactTray.pull (h : m.ExactTray d) {p : J → I} (s : d.Sync p e) :
    (m.pull p).ExactTray e :=
  funext fun j => (h.atIndex _).trans (s.tray j)

end Records

namespace Patch

structure ReadyTray (A : S.Patch) (d : Deck U) (m : S.Records) : Prop where
  exactTray : m.ExactTray d
  ok : A.OK d m

variable {A : S.Patch} {f : Face}

lemma OK.tight_ae (h : A.OK d m) : ∀ᶠ i in U.f, m i = m.tight d i :=
  h.tray.mono fun _ g => Script.Record.ext g rfl rfl

lemma OK.tight (h : A.OK d m) : A.ReadyTray d (m.tight d) :=
  ⟨rfl,h.congr h.tight_ae⟩

lemma ReadyTray.pull (h : A.ReadyTray d m) (p : V.Reindex U) (s : d.Sync p e) :
    (A.pull p).ReadyTray e (m.pull p) :=
  ⟨h.exactTray.pull s,(ok_reindex p s).mp h.ok⟩

lemma ReadyTray.pieces {K : J → Type} {W : ∀ j, UFrame (K j)}
    (h : A.ReadyTray d m) (π : (V.bind W).Reindex U) {e : ∀ j, Deck (W j)}
    (sync : ∀ᶠ j in V.f, d.Sync (fun k => π ⟨j,k⟩) (e j)) :
    ∀ᶠ j in V.f, (A.pull fun k => π ⟨j,k⟩).ReadyTray (e j) (m.pull fun k => π ⟨j,k⟩) :=
  (sync.and ((ok_sample π sync).mp h.ok)).mono fun _ g => ⟨h.exactTray.pull g.1,g.2⟩

/-- The plot in a tempo band at f, with trays tight. -/
def trayPlot (A : S.Patch) (β : TempoBand U) (f : Face) : Plot U S.Records f where
  time := β.time
  works := A.ReadyTray
  agree := Agree

def TrayFuel (A : S.Patch) (β : TempoBand U) (f : Face) : Prop :=
  ∀ d, (A.trayPlot β f).Layout d → Agenda.Can A.agenda d

variable {β : TempoBand U}

open scoped Classical in
lemma TrayFuel.valid [GrowLaw] (h : A.TrayFuel β f) :
    (A.trayPlot β f).Valid where
  tempo := β.valid
  mix := β.mix
  equiv := agree_equivalence
  extend hl Z hs e := by
    obtain ⟨n, g, a⟩ := GrowLaw.extend (A := A) hl.valid hl.nonempty (h _ hl) Z
      (fun x hx => ⟨(hs x hx).1, (hs x hx).2.nonempty, (hs x hx).2.works.ok.toOK⟩) e
    exact ⟨_,⟨hl,g.tight⟩,a⟩

lemma TrayFuel.button (h : A.TrayFuel β f) (l : (A.trayPlot β f).Layout d) :
    (A.trayPlot β f).Station d (A.button d.tray) :=
  ⟨l,rfl,ok_button l.valid (h d l)⟩

lemma tray_singleton (A : S.Patch) (f : Face) {t} (ht : β.time t) (n) :
    (A.trayPlot β f).Layout {⟨t,f,n⟩} :=
  ⟨Deck.valid_singleton _ (β.valid ht),by simpa [trayPlot] using ht,by simp,Finset.singleton_nonempty _⟩

lemma TrayFuel.landing (h : A.TrayFuel β f) {t} (ht : β.time t) (n) :
    (A.trayPlot β f).Apt (A.landing f t n) := by
  have k := h.button (tray_singleton A f ht n)
  have e (c : Card U) : ({c} : Deck U).tray = fun i => {c.ticket i} :=
    funext fun _ => Finset.image_singleton _ _
  rw [e] at k
  exact k

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Theme

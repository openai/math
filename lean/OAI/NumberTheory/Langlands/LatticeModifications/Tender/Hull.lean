module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Lifting quote criteria to inventory checks

On a fixed badge hull (with year-dependent zooms) we assemble the
wordwise criteria. Also allow an eventwise description of the
sigil inventory (`Fast`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tender

open Supply Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {I J : Type} {X : I → WireSys B.N} {Y : J → WireSys B.N}
  {p p' : Purse S X} {q : Purse S Y}
  {U : UFrame I} {V : UFrame J} {f g : Face} {A : Badges} {z : I → Badge → ℕ}
  {w : I → Sigils}

lemma Ripe.works (h : Ripe p U f) (a : Terrain.On U f A z) :
    Agenda.Works (agendas p) U A z where
  pass b s := by
    by_cases c : b.slots.card = 1
    · obtain ⟨x,hx⟩ := h.rich b z ⟨a.sub s,c⟩
      exact ⟨x,pass_iff.mpr fun _ => hx⟩
    refine ⟨fun i => (⊥ : B.Cuts S (X i) _),pass_iff.mpr fun e => (c e).elim⟩
  after b s y hy x hx :=
    pass_iff.mpr fun c => h.supple b z ⟨a.sub s,c⟩ x (pass_iff.mp hx c) y
      (fun j hj => pass_iff.mp (hy j hj))

lemma Rate.lift (h : Rate U f A z) (s : f ⊆ g) : Rate U g A z :=
  ⟨⟨h.face.trans s, h.flight⟩,h.single⟩

lemma Rich.mono (h : Rich p U g) (s : f ⊆ g) : Rich p U f :=
  fun _ _ a => h _ _ (a.lift s)

lemma Supple.mono (h : Supple p U g) (s : f ⊆ g) : Supple p U f :=
  fun _ _ a => h _ _ (a.lift s)

lemma Ripe.mono (h : Ripe p U g) (s : f ⊆ g) : Ripe p U f :=
  ⟨h.rich.mono s,h.supple.mono s⟩

lemma Refines.mono (h : Refines p p' U g) (s : f ⊆ g) : Refines p p' U f :=
  fun _ _ a => h _ _ (a.lift s)

lemma checks_iff (e : w =ᶠ[U.f] lot A z) (x : ∀ i, (B.script S (X i)).Plan) :
    Agenda.Checks (agendas p) U w x ↔
      ∀ a : Badges, a ⊆ A → a.slots.card = 1 → Pass p U a z (fun i => x i _) := by
  constructor
  · intro h a ha
    apply pass_iff.mp
    refine h.pass (e.mono fun i ei => ?_)
    rw [ei]
    exact Finset.image_subset_image ha
  · intro h
    exact Agenda.checks_of_pass e (fun a ha => pass_iff.mpr (h a ha))

lemma Refines.checks (h : Refines p p' U f) (s : Fast U f w)
    {x} (hx : Agenda.Checks (agendas p) U w x) :
    Agenda.Checks (agendas p') U w x := by
  obtain ⟨A,z,a,e⟩ := s
  rw [checks_iff e] at *
  exact fun _ b c => h _ _ ⟨a.sub b,c⟩ _ (hx _ b c)


variable {k : Drop X Y} {b : U.Branch V}

lemma Feeds.mono (h : Feeds k b g p q) (s : f ⊆ g) : Feeds k b f p q :=
  fun _ _ a => h _ _ (a.lift s)

lemma Feeds.checks (h : Feeds k b f p q) (s : Fast U f w)
    {x} (hx : Agenda.Checks (agendas p) U w x)
    {y : ∀ j, (B.script S (Y j)).Plan}
    (hxy : ∀ᶠ i in U.f, (reel S (k i)).On (w i) (x i) y) :
    Agenda.Checks (agendas q) V (w ∘ b.base) y := by
  obtain ⟨A,z,a,e⟩ := s
  refine (checks_iff (z := z ∘ b.base) (b.tendsto.eventually e) _).mpr ?_
  intro u hu c
  refine h u z ⟨a.sub hu,c⟩ _ _ ?_ ((checks_iff e x).mp hx u hu c)
  refine ⟨fun _ j => y j _, ?_, .of_forall fun _ => rfl⟩
  filter_upwards [hxy,e] with i hi ei
  exact hi _ (by rw [ei]; exact Finset.image_subset_image hu)

lemma sends_of_feeds {P : (B.theme S X).Patch} {Q : (B.theme S Y).Patch}
    (hp : P.agenda = agendas p) (hq : Q.agenda = agendas q)
    {u : UFrame I}
    (h : Feeds k (b.intoAfter u) f p q) (s : Fast u f w) :
    (cable S k).Sends b P Q u w := by
  intro x y xy
  rw [hp,hq]
  intro hx
  exact h.checks s hx xy


variable {W : WireSys B.N} {g₀ : W.Junction X}

private lemma pass_inf (h : g₀.Valid U) {R : B.N}
    (D : Finset Sigils) (x : Sigils → W.pred R)
    (y : ∀ i, Sigils → (X i).pred R)
    (hxy : ∀ a ∈ D, g₀.rel (x a) (fun i => y i a)) :
    g₀.rel (D.inf x) (fun i => D.inf (y i)) := by
  induction D using Finset.induction_on with
  | empty => simpa using (h.top (X := R))
  | @insert a D _ ih =>
    simp only [Finset.inf_insert]
    exact h.inf (hxy _ (Finset.mem_insert_self ..))
      (ih fun _ i => hxy _ (Finset.mem_insert_of_mem i))

open Ordinary

set_option backward.isDefEq.respectTransparency.types false in
lemma reel_works (h : g₀.Valid U) : (reel S g₀).Works U where
  lifts _ := h.lifts
  congr e g := h.congr g e
  tie {w p q} hp x y le := by
    have hh : g₀.rel (bound (B.lib S) W w (plug _ _ x))
        (fun i => bound (B.lib S) (X i) w (plug _ _ (y i))) := by
      unfold bound
      refine pass_inf h _ _ _ ?_
      intro a ha
      obtain ⟨n,s⟩ := Finset.mem_erase.mp ha
      refine h.map _ (h.cyl _ ?_)
      by_cases e : a = ∅
      · simp only [plug, ite_eq_left e]
        exact h.top
      · simpa only [plug, ite_eq_right e] using! le a (lt_of_le_of_ne (Finset.mem_powerset.mp s) n)
    by_cases c : Single w <;>
      simp only [Backdrop.theme, Backdrop.script, role, script, c, ite_true, ite_false]
    · exact h.inf hp hh
    exact hh


lemma Falls.works (h : Falls k b) : (cable S k).Works b :=
  h.mono fun _ => reel_works


def FeedsIff (k : Drop X Y) (b : U.Branch V) (f : Face)
    (p : Purse S X) (q : Purse S Y) :=
  ∀ A z, Rate U f A z → ∀ x y, Pays k b (a := lot A z) x y →
    (Pass p U A z x ↔ Pass q V A (z ∘ b.base) y)

lemma FeedsIff.feeds (h : FeedsIff k b f p q) : Feeds k b f p q :=
  fun _ _ a _ _ e => (h _ _ a _ _ e).mp

lemma FeedsIff.mono (h : FeedsIff k b g p q) (s : f ⊆ g) : FeedsIff k b f p q :=
  fun _ _ a => h _ _ (a.lift s)

lemma FeedsIff.checks (h : FeedsIff k b f p q) (s : Fast U f w)
    {x} {y : ∀ j, (B.script S (Y j)).Plan}
    (hxy : ∀ᶠ i in U.f, (reel S (k i)).On (w i) (x i) y) :
    Agenda.Checks (agendas p) U w x ↔
    Agenda.Checks (agendas q) V (w ∘ b.base) y := by
  obtain ⟨A,z,a,e⟩ := s
  rw [checks_iff e, checks_iff (w := w ∘ b.base) (z := z ∘ b.base) (b.tendsto.eventually e)]
  iterate 3 apply forall_congr'; intro
  rename_i u hu c
  refine h u z ⟨a.sub hu,c⟩ _ _ ?_
  refine ⟨fun _ j => y j _, ?_, .of_forall fun _ => rfl⟩
  filter_upwards [hxy,e] with i hi ei
  exact hi _ (by rw [ei]; exact Finset.image_subset_image hu)

end OAI.NumberTheory.Langlands.LatticeModifications.Tender

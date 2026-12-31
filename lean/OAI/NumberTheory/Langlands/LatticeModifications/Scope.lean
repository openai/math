module

public import OAI.NumberTheory.Langlands.LatticeModifications.Smooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Scope of subdeck agendas

A tray determines exactly the inventory of sigils; names/local labels tell us
when any sigil is shared. Compatibility of assignments is imposed on the full
intersection.

The main lemma `Agenda.OK.overlay`: to prescribe on a subdeck, first overlay,
then repair. To keep an earlier prescription it suffices to agree on all
overlaps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply
open scoped Classical

variable {I : Type} {U : UFrame I}

namespace Supply.Deck

abbrev sigils (D : Deck U) (i : I) : Sigils := (D.tray i).sigils

variable {D E F : Deck U} {i : I} {b : Badge} {n : ℕ}

lemma of_badge (h : b ∈ (D.tray i).badges) :
    ∃ a ∈ D, b ∈ (a.ticket i).badges ∧ a.name = b.lane := by
  obtain ⟨_, h, hb⟩ := Finset.mem_biUnion.mp h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
  exact ⟨a, ha, hb, (Ticket.badge_spec hb).1.symm⟩

lemma Valid.mem_sigils (v : D.Valid) :
    (b,n) ∈ D.sigils i ↔
      ∃ a ∈ D, b ∈ (a.ticket i).badges ∧ a.name = b.lane ∧ (a.ticket i).zoom = n := by
  unfold sigils Tray.sigils Tray.badgeZoom Tray.zoom
  rw [Badges.mem_withZoom]
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨a,ha,hb,e⟩ := of_badge h
    exact ⟨_,ha,hb,e,by rw [← e,v.lookup i ha]⟩
  · rintro ⟨a,ha,hb,e,rfl⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ ha, hb⟩, by rw [← e,v.lookup i ha]⟩

lemma Valid.sigils_sub (v : D.Valid) (s : E ⊆ D) (i) : E.sigils i ⊆ D.sigils i := by
  rintro ⟨_,_⟩ h
  obtain ⟨a,ha,k⟩ := (v.sub s).mem_sigils.mp h
  exact v.mem_sigils.mpr ⟨a,s ha,k⟩

lemma Valid.sigils_meet (v : D.Valid) (s : E ⊆ D) (t : F ⊆ D) {w}
    (h : w ⊆ E.sigils i) (k : w ⊆ F.sigils i) : w ⊆ sigils (E ∩ F) i := by
  rintro ⟨_,_⟩ hw
  obtain ⟨a,ha,hb,e,n⟩ := (v.sub s).mem_sigils.mp (h hw)
  obtain ⟨c,hc,_,f,_⟩ := (v.sub t).mem_sigils.mp (k hw)
  have hac := v.names (s ha) (t hc) (e.trans f.symm)
  exact ((v.sub s).sub Finset.inter_subset_left).mem_sigils.mpr
    ⟨a, Finset.mem_inter.mpr ⟨ha,hac ▸ hc⟩,hb,e,n⟩

@[simp]
lemma sigils_empty (i) : sigils (∅ : Deck U) i = ∅ := by
  simp [sigils,tray,Tray.sigils,Tray.badges]

lemma Valid.zoom_seq (v : D.Valid) {a} (ha : a ∈ D) (e : a.name = b.lane) (i) :
    (D.tray i).badgeZoom b = a.tempo.regime.seq i := by
  rw [Tray.badgeZoom, Tray.zoom, ← e, v.lookup i ha]
  rfl

lemma Valid.badges_frozen (v : D.Valid) :
    D.epoch.Frozen (fun i => (D.tray i).badges) := by
  simpa [Tray.badges_eraseZoom] using v.tray_frozen.comp Tray.badges

lemma Valid.sigils_eventually (v : D.Valid) :
    ∀ᶠ i in U.f, ∀ᶠ j in (D.epoch.inn i).f,
      D.sigils j = (D.tray i).badges.withZoom (D.tray j).badgeZoom :=
  Eventually.mono v.badges_frozen fun _ h => h.mono fun _ h => by dsimp only at h; rw [← h]; rfl

lemma Valid.badgeZoom_fresh (v : D.Valid) :
    ∀ᶠ i in U.f, ∀ b ∈ (D.tray i).badges,
      Tendsto (fun j => (D.tray j).badgeZoom b) (D.epoch.inn i).f atTop := by
  have : ∀ᶠ i in U.f, ∀ a ∈ D, Tendsto a.tempo.regime.seq (D.epoch.inn i).f atTop :=
    (eventually_all_finite D.finite_toSet).mpr fun a ha => v.zoom_fresh ha
  filter_upwards [this] with i hi b hb
  obtain ⟨a,ha,_,e⟩ := of_badge hb
  simp_rw [v.zoom_seq ha e]
  exact hi _ ha

end Supply.Deck

namespace Agenda

variable {S : I → Script} {A : ∀ i, Agenda (S i)}
  {D E F : Deck U} {x y z : ∀ i, (S i).Plan}

/-- Overlay all entries subordinate to E. -/
def replace (x : ∀ i, (S i).Plan) (E : Deck U) (y : ∀ i, (S i).Plan) :
    ∀ i, (S i).Plan :=
  fun i w => if w ⊆ E.sigils i then y i w else x i w

lemma Agree.refl (D : Deck U) (x : ∀ i, (S i).Plan) : Agree D x x :=
  .of_forall fun _ _ _ => rfl

lemma Agree.symm (h : Agree D x y) : Agree D y x :=
  h.mono fun _ h _ hw => (h _ hw).symm

lemma Agree.trans (h : Agree D x y) (k : Agree D y z) : Agree D x z :=
  (h.and k).mono fun _ h _ hw => (h.1 _ hw).trans (h.2 _ hw)

lemma Agree.sub (v : D.Valid) (s : E ⊆ D) (h : Agree D x y) : Agree E x y :=
  h.mono fun _ h _ hw => h _ (hw.trans (v.sigils_sub s _))

lemma agree_replace (x : ∀ i, (S i).Plan) (E : Deck U) (y) :
    Agree E (replace x E y) y :=
  .of_forall fun _ _ hw => ite_eq_left hw

lemma Agree.replace (v : D.Valid) (s : E ⊆ D) (t : F ⊆ D)
    (h : Agree F x z) (k : Agree (E ∩ F) y z) :
    Agree F (Agenda.replace x E y) z := by
  filter_upwards [h,k] with i h k w hw
  unfold Agenda.replace
  split_ifs with he
  · exact k w (v.sigils_meet s t he hw)
  exact h w hw

def On (D : Deck U) (x : ∀ i, (S i).Plan) : Prop :=
  ∀ᶠ i in U.f, (x i).On (D.sigils i)

lemma On.sub (v : D.Valid) (s : E ⊆ D) (h : On D x) : On E x :=
  h.mono fun _ h => h.mono (v.sigils_sub s _)

lemma agree_overlap (hx : On E x) (hy : On F y)
    (h : (E ∩ F).Nonempty → Agree (E ∩ F) x y) : Agree (E ∩ F) x y := by
  obtain he|hne := Finset.eq_empty_or_nonempty (E ∩ F)
  · rw [he]
    filter_upwards [hx,hy] with i hx hy
    change (x i).Match (y i) (Deck.sigils (∅ : Deck U) i)
    rw [Deck.sigils_empty]
    exact Script.Plan.match_empty hx hy
  exact h hne

def repair (x : ∀ i, (S i).Plan) := fun i => (x i).repair

lemma on_repair (D : Deck U) (x : ∀ i, (S i).Plan) : On D (repair x) :=
  .of_forall fun _ => Script.Plan.on_repair _ _

lemma Agree.repair (h : Agree D x y) (hy : On D y) : Agree D (Agenda.repair x) y :=
  (h.and hy).mono fun _ e => Script.Plan.Match.repair e.1 e.2

def Thin (A : ∀ i, Agenda (S i)) (D : Deck U) (x : ∀ i, (S i).Plan) : Prop :=
  ∀ E : Deck U, E ⊆ D → E.Nonempty → ∀ᶠ i in U.f,
    Loose A (E.epoch.inn i) E.sigils x

lemma OK.thin (h : OK A D x) : Thin A D x :=
  fun E s hn => (h.checks E s hn).mono fun _ h n =>
    (h n).mono fun _ h _ hw _ => h _ hw

lemma OK.sub (v : D.Valid) (s : E ⊆ D) (h : OK A D x) : OK A E x where
  on := On.sub v s h.on
  checks _ t := h.checks _ (t.trans s)

lemma Can.thin (v : D.Valid) (k : Can A D) : Thin A D (fun i => autoPlan (A i)) := by
  intro E s hn
  filter_upwards [k E s hn,(v.sub s).sigils_eventually,(v.sub s).badgeZoom_fresh] with i hi
  exact hi.auto

lemma Thin.repair (v : D.Valid) (k : Can A D) (h : Thin A D x) :
    OK A D (Agenda.repair x) where
  on := on_repair D x
  checks E s hn := by
    filter_upwards [k E s hn,(v.sub s).sigils_eventually,h E s hn] with i ki e hi
    exact ki.repair e hi

lemma Thin.applies (v : E.Valid) (s : F ⊆ D) (t : F ⊆ E) (h : Thin A D x) :
    ∀ᶠ i in U.f, Loose A (E.epoch.inn i) F.sigils x := by
  obtain rfl|hn := Finset.eq_empty_or_nonempty F
  · refine .of_forall fun i n => .of_forall fun j w hw hn => ?_
    rw [Deck.sigils_empty] at hw
    exact absurd (Finset.subset_empty.mp hw) hn.ne_empty
  filter_upwards [UFrame.Epoch.refine (v.epoch_mono t hn),
    E.epoch.eventually_iff.mp (h F s hn)] with i r hi n
  exact (r _).mpr (hi.mono fun _ h => h n)

lemma Thin.replace (v : D.Valid) (s : E ⊆ D) (hx : Thin A D x) (hy : Thin A E y) :
    Thin A D (Agenda.replace x E y) := by
  intro F t hn
  filter_upwards [hx F t hn,
    hy.applies (v.sub t) (F := E ∩ F) Finset.inter_subset_left Finset.inter_subset_right]
    with i hx hy n
  filter_upwards [hx n,hy n] with j hx hy w hw hn
  unfold Agenda.replace
  split_ifs with he
  · exact hy w (v.sigils_meet s t he hw) hn
  exact hx w hw hn

lemma OK.overlay (v : D.Valid) (k : Can A D)
    (s : E ⊆ D) (hx : OK A D x) (hy : OK A E y) :
    OK A D (repair (replace x E y)) :=
  (hx.thin.replace v s hy.thin).repair v k

lemma Can.glue (v : D.Valid) (k : Can A D) {α : Type*} (Z : Finset α)
    (F : α → Deck U) (y : α → ∀ i, (S i).Plan)
    (s : ∀ a ∈ Z, F a ⊆ D)
    (g : ∀ a ∈ Z, OK A (F a) (y a))
    (h : ∀ a ∈ Z, ∀ b ∈ Z,
      (F a ∩ F b).Nonempty → Agree (F a ∩ F b) (y a) (y b)) :
    ∃ x, OK A D x ∧ ∀ a ∈ Z, Agree (F a) x (y a) := by
  induction Z using Finset.induction with
  | empty =>
    exact ⟨_, (k.thin v).repair v k, by simp⟩
  | @insert a Z _ ih =>
    have ma := Finset.mem_insert_self a Z
    have incl := Finset.subset_insert a Z
    obtain ⟨x,hx,e⟩ := ih (fun _ h => s _ (incl h)) (fun _ h => g _ (incl h))
      (fun _ ha _ hb => h _ (incl ha) _ (incl hb))
    refine ⟨_, hx.overlay v k (s a ma) (g a ma), fun b hb => Agree.repair ?_ (g b hb).on⟩
    obtain rfl | hb' := Finset.mem_insert.mp hb
    · exact agree_replace x _ _
    exact (e b hb').replace v (s a ma) (s b hb) (agree_overlap
      (g a ma).on (g b hb).on (h a ma b hb))

end Agenda
end OAI.NumberTheory.Langlands.LatticeModifications

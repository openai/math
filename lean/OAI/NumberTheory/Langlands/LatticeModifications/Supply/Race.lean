module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
public import OAI.NumberTheory.Langlands.LatticeModifications.Regime

/-!
# Clock freezing and microscopic speed order
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Filter

namespace Tray

def lane (T : Tray) (n : ℕ) : Prop := ∃ p ∈ T, p.name = n

structure Sync (T T' : Tray) : Prop where
  names : T.Names
  names' : T'.Names
  erase : T.eraseZoom = T'.eraseZoom
  lt {n n'} : T.lane n → T.lane n' → (T.zoom n < T.zoom n' ↔ T'.zoom n < T'.zoom n')

/-- Strictly slower than, as read from tray. Defeq `Tray.slower` in `Vacuum`. -/
def lags (T : Tray) (x y : Badge) : Prop :=
  T.zoom x.lane < T.zoom y.lane ∨ (T.zoom x.lane = T.zoom y.lane ∧ y.exp < x.exp)

variable {I : Type}

/-- Microscopic race for a sequence of trays with frozen clock representative T. -/
structure Race (T : Tray) (U : UFrame I) (t : I → Tray) : Prop where
  sync : ∀ᶠ i in U.f, T.Sync (t i)
  flight : Flight U T.badges Badge.chip (fun i => (t i).micro)
  lags {x y} : x ∈ T.badges → y ∈ T.badges →
    (T.lags x y ↔ FasterChip U y.chip (fun i => (t i).micro y)
                            x.chip (fun i => (t i).micro x))


def lagsKey (T : Tray) (x : Badge) : ℕ ×ₗ OrderDual ℚ := toLex (T.zoom x.lane, x.exp)

variable {T T' : Tray} {n n' : ℕ} {x y : Badge}

lemma lags_iff : T.lags x y ↔ T.lagsKey x < T.lagsKey y := by rw [Prod.Lex.lt_iff]; rfl

lemma lags_irrefl : ¬ T.lags x x := lags_iff.not.mpr (lt_irrefl _)

lemma of_badge (hx : x ∈ T.badges) : T.lane x.lane ∧ ∃ r : Request, x = r.badge := by
  obtain ⟨_,hp,hx⟩ := Finset.mem_biUnion.mp hx
  exact ⟨⟨_,hp,(Ticket.badge_spec hx).1.symm⟩,(Ticket.badge_spec hx).2.2⟩

lemma exp_injective (hx : x ∈ T.badges) (hy : y ∈ T.badges) (e : x.exp = y.exp) : x = y := by
  obtain ⟨r,rfl⟩ := (of_badge hx).2
  obtain ⟨s,rfl⟩ := (of_badge hy).2
  have e : r.expo = s.expo := Subtype.ext e
  have p := expEmbedding.injective e
  have d := congrArg (fun t : Priority =>
    (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex t).2).2).2).2).2).2) p
  apply congrArg
  exact Request.enc.injective (by cases r <;> cases s <;> exact d)

lemma lags_total (hx : x ∈ T.badges) (hy : y ∈ T.badges) (ne : x ≠ y) :
    T.lags x y ∨ T.lags y x := by
  rw [lags_iff,lags_iff]
  exact lt_or_gt_of_ne (fun e => ne (exp_injective hx hy (congrArg (fun t => (ofLex t).2) e)))

lemma lane_erase : T.eraseZoom.lane n ↔ T.lane n := by simp [lane,eraseZoom,Ticket.eraseZoom]

namespace Sync
variable (s : T.Sync T')
include s

lemma lane : T.lane n ↔ T'.lane n := by rw [← lane_erase,s.erase,lane_erase]

lemma symm : T'.Sync T :=
  ⟨s.names', s.names, s.erase.symm, fun h h' => (s.lt (s.lane.mpr h) (s.lane.mpr h')).symm⟩

lemma badges : T.badges = T'.badges := by rw [← badges_eraseZoom,s.erase,badges_eraseZoom]

lemma tokens : T.kit.tokens = T'.kit.tokens := by rw [← tokens_eraseZoom,s.erase,tokens_eraseZoom]

lemma eq (h : T.lane n) (h' : T.lane n') :
    T.zoom n = T.zoom n' ↔ T'.zoom n = T'.zoom n' := by
  have := s.lt h h'
  have := s.lt h' h
  omega

lemma lags (hx : x ∈ T.badges) (hy : y ∈ T.badges) : T.lags x y ↔ T'.lags x y :=
  or_congr (s.lt (of_badge hx).1 (of_badge hy).1)
    (and_congr (s.eq (of_badge hx).1 (of_badge hy).1) Iff.rfl)

end Sync
end Tray

variable {I : Type} {U : UFrame I} {D : Deck U} {a b : Card U}

lemma bigMicro_zoomMicro {f : I → ℕ} (h : Tendsto f U.f atTop) :
    BigMicro U (fun i => zoomMicro (f i)) :=
  tendsto_atTop_add_const_left _ _
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h))

namespace Deck

lemma tray_lane {i n} : (D.tray i).lane n ↔ ∃ a ∈ D, a.name = n := by
  simp [Tray.lane,tray,Card.ticket]

lemma Valid.zoom (v : D.Valid) (i) (ha : a ∈ D) :
    (D.tray i).zoom a.name = a.tempo.regime.seq i := by
  rw [Tray.zoom,v.lookup i ha]; rfl

lemma Focus.zoom_lt {i} (f : D.Focus i) (v : D.Valid) (ha : a ∈ D) (hb : b ∈ D) :
    (D.tray i).zoom a.name < (D.tray i).zoom b.name ↔
    a ≤ b ∧ a.tempo.regime ≠ b.tempo.regime := by
  rw [v.zoom i ha,v.zoom i hb]
  constructor
  · intro h
    exact ⟨(v.chain _ ha _ hb).resolve_right fun k => h.not_ge ((f.cmp hb ha).mp k).2.1,
           fun e => h.ne (by rw [e])⟩
  · exact fun ⟨h,k⟩ => lt_of_le_of_ne ((f.cmp ha hb).mp h).2.1 (fun e => k (f.regime ha hb e))

lemma Valid.sync (v : D.Valid) :
    ∀ᶠ i in U.f, ∀ᶠ j in (D.epoch.inn i).f, (D.tray i).Sync (D.tray j) := by
  filter_upwards [v.tray_frozen,v.focus,D.epoch.eventually_iff.mp v.focus] with i h f g
  filter_upwards [h,g] with j e g
  refine ⟨v.tray_names _,v.tray_names _,e.symm,fun h h' => ?_⟩
  obtain ⟨_,a,rfl⟩ := tray_lane.mp h
  obtain ⟨_,b,rfl⟩ := tray_lane.mp h'
  rw [f.zoom_lt v a b,g.zoom_lt v a b]

namespace Valid
variable (v : D.Valid)
include v

lemma faster (ha : a ∈ D) (hb : b ∈ D) (h : a ≤ b) (k : a.tempo.regime ≠ b.tempo.regime) :
    ∀ᶠ i in U.f, FasterMicro (D.epoch.inn i)
      (fun j => zoomMicro (b.tempo.regime.seq j))
      (fun j => zoomMicro (a.tempo.regime.seq j)) := by
  unfold FasterMicro
  apply UFrame.Epoch.weaken (v.epoch_le hb)
  have e := ((v.tempo _ ha).regime.frozen.mono ((show _ ∨ _ from h.1.2).resolve_left k).1)
  filter_upwards [e,(v.tempo _ hb).regime.fresh] with i f g
  apply Tendsto.congr' _ (tendsto_const_nhds.div_atTop (bigMicro_zoomMicro g).lg
    (a := (zoomMicro (a.tempo.regime.seq i)).lg ^ 2))
  filter_upwards [f] with j e
  rw [e]

lemma micro {x : Badge} (ha : a ∈ D) (e : a.name = x.lane) :
    (fun j => (D.tray j).micro x) = (fun j => zoomMicro (a.tempo.regime.seq j)) := by
  funext j
  rw [Tray.micro,←e,v.zoom j ha]

theorem race : ∀ᶠ i in U.f, (D.tray i).Race (D.epoch.inn i) D.tray := by
  have g : ∀ᶠ i in U.f, ∀ a ∈ D, ∀ b ∈ D, a ≤ b ∧ a.tempo.regime ≠ b.tempo.regime →
      FasterMicro (D.epoch.inn i)
        (fun j => zoomMicro (b.tempo.regime.seq j)) (fun j => zoomMicro (a.tempo.regime.seq j)) := by
    refine (eventually_all_finset D).mpr fun a ha => (eventually_all_finset D).mpr fun b hb => ?_
    by_cases h : a ≤ b ∧ a.tempo.regime ≠ b.tempo.regime
    · exact (v.faster ha hb h.1 h.2).mono fun _ r _ => r
    · exact Eventually.of_forall fun _ k => (h k).elim
  filter_upwards [v.sync,v.focus,g,(eventually_all_finset D).mpr (fun _ a => v.zoom_fresh a)]
    with i s f g h
  have g' (x) (hx : x ∈ (D.tray i).badges) (y) (hy : y ∈ (D.tray i).badges)
      (e : (D.tray i).lags x y) :
      FasterChip (D.epoch.inn i) y.chip (fun j => (D.tray j).micro y)
                                x.chip (fun j => (D.tray j).micro x) := by
    obtain ⟨_,ha,a⟩ := tray_lane.mp (Tray.of_badge hx).1
    obtain ⟨_,hb,b⟩ := tray_lane.mp (Tray.of_badge hy).1
    rw [v.micro ha a,v.micro hb b]
    unfold Tray.lags at e
    rw [←a,←b] at e
    rcases e with e|⟨e,d⟩
    · exact (g _ ha _ hb ((f.zoom_lt v ha hb).mp e)).chip
    · rw [v.zoom i ha,v.zoom i hb] at e
      rw [f.regime ha hb e]
      exact .same (Rat.cast_lt.mpr d)
  have big : ∀ x ∈ (D.tray i).badges, BigMicro (D.epoch.inn i) (fun j => (D.tray j).micro x) := by
    intro x hx
    obtain ⟨_,ha,a⟩ := tray_lane.mp (Tray.of_badge hx).1
    rw [v.micro ha a]
    exact bigMicro_zoomMicro (h _ ha)
  refine ⟨s,⟨big,?_,.canonical big (fun _ _ => rfl)⟩,?_⟩
  · intro x hx y hy _ n
    exact (Tray.lags_total hy hx n.symm).imp (g' _ hy _ hx) (g' _ hx _ hy)
  · intro x y hx hy
    refine ⟨g' _ hx _ hy,fun h => ?_⟩
    rcases eq_or_ne x y with rfl|n
    · exact (FasterChip.not_self _ _ _ h).elim
    exact (Tray.lags_total hx hy n).resolve_right (fun k => h.asymm (g' _ hy _ hx k))

end Valid
end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Supply

module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture

/-!
# Factory and rise at XP stations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {d : Deck U}
  {σ : Type}

abbrev works (t : Torches x p) (F : Face) (m : T.Records) (s : ℕ → ℕ)
    (f : Fee) :=
  t.axis F m s f.width f.yaw

variable {t : Torches x p}
namespace Funds

variable (g : t.Funds U F a m b s d)
include g

omit g in
lemma early (f : Fee) : (t.works F m s f).Early (m.station U F) :=
  chandler_early (by change 3 < 5; decide)

lemma breaks : ∃ l, Daybreak (m.station U F).U (m.station U F).K (m.station U F).F l :=
  ⟨_, g.age.decks.daybreak⟩

lemma atLabel {z} (hz : (t.decree U F a m).head.cone.Pos (Lab.qr z)) :
    (Fee.atLabel F z).Live F a ∧
      (t.decree U F a m).head.lab ((Fee.atLabel F z).pace (I := I) 1) = z :=
  ⟨Fee.live_atLabel g.age.nonempty g.lit.pos hz, (Fee.lab _).trans (Fee.label_atLabel ..)⟩

variable (peer : (t.duo F a m).Peer (m.station U F) (head F a))
include peer

lemma factory {f : σ → Fee} (h : ∀ i, (f i).Live F a) :
    Forge.Factory (t.works F m s ∘ f) (t.decree U F a m) (fun i => (f i).pace) :=
  ⟨fun _ => g.stocks _ _, fun i => g.backs peer (h i)⟩

lemma burst {f : Fee} (h : f.Live F a) :
    (t.works F m s f).Burst f.pace (t.decree U F a m) (fun _ => True) :=
  (g.backs peer h).burst (g.stocks _ _) (early f) (fun _ => g.breaks)

lemma surges : Forge.Surges (t.decree U F a m) (fun _ => True) :=
  fun _ hz => ⟨_,_,g.burst peer (g.atLabel hz).1,(g.atLabel hz).2⟩

lemma rise [Forge.BurstLaw] : (t.decree U F a m).Rise :=
  (g.surges peer).rise g.basic

lemma resourced : Forge.Resourced (t.decree U F a m) (F.light s) :=
  fun z hz => ⟨t.works F m s (Fee.atLabel F z),_, le_refl (F.light s),
    (g.atLabel hz).2, g.stocks _ _, g.backs peer (g.atLabel hz).1⟩

lemma renew [Forge.WheelLaw] : (t.decree U F a m).GridRenew (F.light s) :=
  (g.resourced peer).gridRenew g.basic

end Funds
end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge

open Supply

variable {I : Type} {M : Machine I}

lemma Candles.thin {s : Station I} {p q : Forge M}
    {D ι : Type} [AddCommGroup D] {b : Lamps M} {d : Duplex b D}
    {h : Heading D ι} {θ : ℚ →+ Entry I D}
    (a : q.Candles s d h θ)
    (dim : p.n = q.n)
    (b : ∀ E k, ∀ᶠ i in s.U.f, ∀ m A v, p.Atom s E k i m A v →
      ∃ m', q.Atom s E k i m' A v) : p.Candles s d h θ := by
  obtain ⟨np,x,z,r,u⟩ := p
  obtain ⟨nq,y,w,t,c⟩ := q
  change np = nq at dim
  subst nq
  intro E u₀
  obtain ⟨m,f,g⟩ := a E u₀
  refine ⟨m,f,?_⟩
  intro k hk hkm l hl Y P v hv e
  apply g k hk hkm l hl v hv
  filter_upwards [e,b E k] with i pi bi
  apply pi.mono
  rintro _ A v ⟨z,h⟩
  exact bi z _ _ h

lemma Factory.same {σ D D' ι ι' : Type} [Countable σ] [AddCommGroup D] [AddCommGroup D']
    {e : Edict M D ι} {e' : Edict M D' ι'}
    {p : σ → Forge M} {θ θ'}
    (a : Factory p e θ)
    (b : ∀ i, (p i).Backs (θ' i) e')
    (g : e.Basic) (eq : e.toWharf = e'.toWharf) :
    ∃ x : Wheel p, x.Ok e θ ∧ x.Ok e' θ' := by
  obtain ⟨P,plan,_⟩ := fresh_plan g.toBasic Usage.empty
  obtain ⟨t,ht⟩ := Countable.exists_injective_nat σ
  have plan' := plan
  rw [eq] at plan'
  have both (i : σ) :
      Slow e.st.U (fun k =>
        (p i).Deploy (θ i) e ((p i).pack P (t i) e.st.F e.guard k) ∧
        (p i).Deploy (θ' i) e' ((p i).pack P (t i) e'.st.F e'.guard k)) := by
    refine (deploy_slow plan (a.stocks i) (a.backs i) (t i)).and ?_
    rw [eq]
    exact deploy_slow plan' (eq ▸ a.stocks i) (b i) _
  choose k _ q using fun i => (both i).exists
  refine ⟨_,ok_make plan ht (fun i => (q i).1),?_⟩
  rw [eq]
  exact ok_make plan' ht (fun i => (q i).2)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Funds

open PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {d : Deck U}
  {t : Torches x p}

variable (g : t.Funds U F a m b s d)
  (peer : (t.duo F a m).Peer (m.station U F) (head F a))

include g peer

lemma bare_candles {w} (v : Live F a w 0) :
    (x.axis b s m w).Candles (m.station U F) (t.office F a m).duo
      (head F a) (pace w 0) := by
  apply (g.candles peer v).thin (Fee.height (u := ⟨w,0⟩) v s)
  intro E k
  filter_upwards [g.joined] with i hi
  rintro _ A z ⟨chip,d,allow⟩
  refine ⟨(),chip,d,?_⟩
  change (t i).punch (m i) (mesh (k i) * 0) A z
  rw [mul_zero]
  exact hi _ chip.legal chip.fits (chip.steps rfl) z allow

lemma bare_backs {w} (v : Live F a w 0) :
    (x.axis b s m w).Backs (pace w 0) (t.decree U F a m) := by
  refine Torches.backs ⟨v.white.nonneg,v.white.supports,?_,?_⟩ (g.bare_candles peer v)
  · exact one_smul ℚ w
  · exact funext fun _ => one_smul ℚ w

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Funds

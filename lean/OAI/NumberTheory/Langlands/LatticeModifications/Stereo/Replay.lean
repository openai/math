module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.Hue

/-!
# Replaying receipts

If an appointment is repeated on a larger index set with matching
terrain near all the sticker colors, old FG issues still earn.
The extension might have more centers (the angular diversity problem).
We transfer the covering inequalities uniformly over centers. Conversely,
lower bounds for the tariff transfer by carrying a finite book of coupons forward.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Almanac Anchor Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {I J : Type} {U : UFrame I} {V : UFrame J}
    [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p}
    {a : S.QuakeShape} {b : Banner l a} {Ω : Plaque S}

structure InFrame (f : Face) (s : Shipment) : Prop where
  x : s.x.forget.face ⊆ f
  y : s.y.forget.face ⊆ f
  w : s.w.forget.face ⊆ f

namespace Replay

abbrev sale (o : Outpost B) {l : S.Scope o.p} (b : Banner l a)
    (t : Terrain l (fun _ => a)) (s : Shipment) :=
  (prospectus o b (fun _ : Unit => t) (fun _ => s)).receipt ()

theorem sale_heq {t t' : Terrain l (fun _ => a)} {s s' : Shipment} {f}
    (h : Mirror f t t') (i : InFrame f s) (e : s = s') (p : Portico S) (q : Fare)
    {c : b.Center t.venue} {d : b.Center t'.venue} (m : c ≍ d) :
    sale o b t s p q c ≍ sale o b t' s' p q d := by
  subst s'
  rcases t with ⟨C,L,v⟩
  rcases t' with ⟨C',L',v'⟩

  have vv : v = v' := h.venue
  subst v'
  have ed : c = d := eq_of_heq m
  subst d
  apply heq_of_eq
  have wa (w : Sigils) (hw : w.forget.face ⊆ f) (j : ℕ) (foot : Blot S)
      (d : Option ((v.quake j).String false)) (r : ℝ) :
      Terrain.signet (j := j) o ⟨C,L,v⟩ foot d r w = Terrain.signet (j := j) o ⟨C',L',v⟩ foot d r w := by
    unfold Terrain.signet
    rw [Terrain.wax_congr o v ((h.mono hw).colors) ((h.mono hw).side)]
  exact congrArg₂ (s.actual S o)
    (wa s.x i.x b.x (p.left b.w) c q.1)
    (wa s.y i.y b.z (p.right b.w) (b.centerZ v c) q.2)

variable {T : I → Terrain l (fun _ => a)} {T' : J → Terrain l (fun _ => a)}
    {s : I → Shipment} {s' : J → Shipment} {μ ν : ℝ}
    {x : ∀ i, o.Cuts S (s i).w} {y : ∀ j, o.Cuts S (s' j).w}

theorem cover [U.CI] (h : (prospectus o b T s).Invests U μ)
    (earned : (prospectus o b T s).Earns U Ω x)
    (p : Portico S) (rd : b.Reads p) (pi : p.Inside Ω)
    (q : Fare) (qf : q.Fits b.j)
    (δ : ℝ) (δp : 0 < δ) (ε : ℝ) (εp : 0 < ε) :
    ∀ᶠ i in U.f, ∀ c, b.Near (T i).venue δ c →
      gap (sale o b (T i) (s i) p q c) (x i) / (T i).unit B.gears (s i).w ≤ ε := by
  by_contra a
  have bad := Ultrafilter.eventually_not.mpr a
  push Not at bad
  obtain ⟨c, hc⟩ := U.eventually_exists.mp bad
  let d : b.Plaint (venues T) := ⟨p,q,c⟩
  have gd : d.Good U Ω :=
    ⟨⟨rd, qf, δ, δp, hc.mono fun _ i => i.1⟩, pi⟩
  have z := (h.gift_le_iff earned).mp le_rfl d gd
  obtain ⟨i, hi, he⟩ := (hc.and (z.eventually (gt_mem_nhds εp))).exists
  exact hi.2.asymm he

omit [VelocityKit.{0}] in
private theorem center_exists {u v : Venue l (fun _ => a)} (e : u = v)
    {δ c} (h : b.Near u δ c) : ∃ d, b.Near v δ d ∧ c ≍ d := by
  subst v
  exact ⟨_, h, .refl _⟩

omit [VelocityKit.{0}] in
private theorem gap_heq {u v : Sigils} (e : u = v)
    {x x' : o.Cuts S u} {y y' : o.Cuts S v}
    (h : x ≍ y) (h' : x' ≍ y') :
    gap x x' = gap y y' := by
  subst v; rw [eq_of_heq h, eq_of_heq h']

omit [VelocityKit.{0}] in
private theorem rk_heq {u v : Sigils} (e : u = v)
    {x : o.Cuts S u} {y : o.Cuts S v}
    (h : x ≍ y) : rk x = rk y := by
  subst v; rw [eq_of_heq h]

omit [VelocityKit.{0}] in
private theorem sup_heq {u v : Sigils} (e : u = v) {D : Type*} {s : Finset D}
    {x : D → o.Cuts S u} {y : D → o.Cuts S v}
    (h : ∀ d ∈ s, x d ≍ y d) : s.sup x ≍ s.sup y := by
  subst v
  exact heq_of_eq (Finset.sup_congr rfl fun d hd => eq_of_heq (h d hd))

variable {φ : V.Reindex U} {f : Face}

structure At (f : Face) (t t' : Terrain l (fun _ => a)) (s s' : Shipment) : Prop where
  mirror : Mirror f t t'
  spot : InFrame f s
  same : s = s'

omit [VelocityKit.{0}] in
lemma At.word {t t' : Terrain l (fun _ => a)} {s s'} (h : At f t t' s s') :
    s.w = s'.w := by rw [h.same]

omit [VelocityKit.{0}] in
lemma At.unit {t t' : Terrain l (fun _ => a)} {s s'} (h : At f t t' s s') :
    t.unit B.gears s.w = t'.unit B.gears s'.w := by
  rw [← h.same]
  exact Terrain.unit_congr (h.mirror.mono h.spot.w).colors _

variable (atYear : ∀ᶠ j in V.f, At f (T (φ j)) (T' j) (s (φ j)) (s' j))

include atYear

omit [VelocityKit.{0}] in
theorem rk_copy {c : ℝ} (hx : Tendsto (fun i =>
     rk (x i) / (T i).unit B.gears (s i).w) U.f (𝓝 c))
    (e : ∀ᶠ j in V.f, x (φ j) ≍ y j) :
    Tendsto (fun j => rk (y j) / (T' j).unit B.gears (s' j).w) V.f (𝓝 c) :=
  (hx.comp φ.tendsto).congr' <|
    (atYear.and e).mono fun _ a => congrArg₂ (· / ·) (rk_heq a.1.word a.2) a.1.unit

lemma carried (d : b.Plaint (venues T)) (gd : d.Good U Ω) :
    ∃ e : b.Plaint (venues T'), e.Good V Ω ∧
      ∀ᶠ j in V.f, (prospectus o b T s).sale d (φ j) ≍
        (prospectus o b T' s').sale e j := by
  obtain ⟨δ,pos,nr⟩ := gd.nears
  have h := (atYear.and (φ.tendsto.eventually nr)).mono fun _ ⟨a,n⟩ =>
    center_exists a.mirror.venue n
  obtain ⟨c, hc⟩ := V.eventually_exists.mp h
  let e : b.Plaint (venues T') := ⟨d.port, d.q, c⟩
  refine ⟨e, ⟨⟨gd.reads, gd.fits, δ, pos, hc.mono fun _ a => a.1⟩, gd.inside⟩, ?_⟩
  filter_upwards [atYear, hc] with j a h
  exact sale_heq a.mirror a.spot a.same d.port d.q h.2

variable [U.CI] [V.CI]
    (hp : (prospectus o b T s).Invests U μ)
    (hq : (prospectus o b T' s').Invests V ν)

include hp hq

theorem shelf :
    rk ((prospectus o b T s).gift U Ω) ≤ rk ((prospectus o b T' s').gift V Ω) := by
  let D := {d : b.Plaint (venues T) // d.Good U Ω}
  choose e ge he using fun d : D => carried atYear d.val d.property
  apply Stores.bound
  intro z
  have tx := Tariff.Tracks.finset_sup (s := z) fun (d : D) _ => hp.tracks d.property
  have ty := Tariff.Tracks.finset_sup (s := z) fun (d : D) _ => hq.tracks (ge d)
  have earn := (Filter.eventually_all_finset z).mpr
    (fun (d : D) _ => he d)
  refine le_trans (le_of_eq (tendsto_nhds_unique
    (rk_copy atYear tx.tendsto_rk ?_) ty.tendsto_rk)) ?_
  · filter_upwards [earn, atYear] with j en a
    exact sup_heq a.word en
  · exact rk_mono (Finset.sup_le fun d _ => hq.upper (ge d))

theorem earns (earned : (prospectus o b T s).Earns U Ω x)
    (e : ∀ᶠ j in V.f, x (φ j) ≍ y j) :
    (prospectus o b T' s').Earns V Ω y := by
  have t := rk_copy atYear (Tariff.Tracks.tendsto_rk earned) e
  have paid : (actualTariff o T' s' V).Paid y := t.isBoundedUnder_le
  refine ⟨paid, Eq.symm (eq_of_le_of_rk_ge ((hq.gift_le_iff paid.tracks).mpr ?_)
    ((tendsto_nhds_unique paid.tracks.tendsto_rk t).le.trans
      (shelf atYear hp hq)))⟩
  intro d gd
  obtain ⟨δ,pos,nr⟩ := gd.nears
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le (div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le), ?_⟩
  intro ε h
  have bound := φ.tendsto.eventually
    (cover hp earned d.port gd.reads gd.inside d.q gd.fits δ pos (ε/2) (half_pos h))
  filter_upwards [bound, nr, atYear, e] with j bd nd a ej
  obtain ⟨c, hc, ce⟩ := center_exists a.mirror.venue.symm nd
  have b := bd c hc
  rw [gap_heq a.word (sale_heq a.mirror a.spot a.same d.port d.q ce.symm) ej, a.unit] at b
  exact b.trans_lt (half_lt_self h)

end Replay

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo

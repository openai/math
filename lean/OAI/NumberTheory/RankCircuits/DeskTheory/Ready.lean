module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Chase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω]

/-- Line through a reel, forming a cone with the clock variables.
We record the slope of the charge along that line. -/
structure Rail (x : Reel C Ω α) (M : ℝ → Reel C Ω α) (r : ℝ) : Prop where
  zero : M 0 = x
  onto : Function.Surjective x.port
  pulse (a) : (M a).Pulse
  ported (a) : (M a).Ported
  joined (a b) : Joined (M a) (M b) (M (a+b))
  scaled {t : ℝ} (ht : 0 ≤ t) (a) : Scaled (M a) (M (t*a)) t
  q (a s) : ((M a).shot s).q = (x.shot s).q + a*r

/-- A line such that positive displacement implements a slide: move
the base configuration left, with an added read at zero. -/
structure Mobile (x : Reel C Ω α) (M : ℝ → Reel C Ω α) (r : ℝ) : Prop
    extends Rail x M r where
  slide {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ s in horizon, Match ((M a).shot s).cfg
      (shift (-a) (x.shot s).cfg + send 0 x.port)

/-- A stock ready for movement, with arbitrarily far behind trails.
These will be the desks. -/
structure Ready (x : Reel C Ω α) : Prop extends Stock x where
  behind : x.Behind
  mobile : ∃ M, Mobile x M x.e

variable {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r a : ℝ}

namespace Rail

variable (h : Rail x M r)
include h

lemma port (a) : (M a).port = x.port := by
  rw [← h.zero]
  exact (h.joined a 0).left.trans (h.joined a 0).right.symm

lemma stock : x.Stock where
  toPulse := h.zero ▸ h.pulse 0
  onto := h.onto
  ported := h.zero ▸ h.ported 0
  joined := by simpa [h.zero] using h.joined 0 0
  hom := by
    intro t ht s hs
    simpa [h.zero] using (h.scaled ht 0).eq hs

lemma reaches (a b) : (M a).Reaches (M b) :=
  ⟨_,h.pulse (b-a),h.ported _,by simpa using h.joined a (b-a)⟩

lemma roll (a) : (M a).Roll :=
  ⟨h.pulse a,h.reaches ..⟩

lemma out (a) : x.Reaches (M a) := h.zero ▸ h.reaches 0 a

lemma back (a) : (M a).Reaches x := h.zero ▸ h.reaches a 0

lemma price (a) (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    (M a).price v T = x.price v T :=
  le_antisymm
    (h.stock.roll.reaches_le (h.roll a) (h.out a) v hT)
    ((h.roll a).reaches_le h.stock.roll (h.back a) v hT)

end Rail

namespace Mobile

variable (h : Mobile x M r)
include h

lemma chase (ha : 0 ≤ a) : Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r) where
  port := h.port _
  recover := by simpa only [trial_cfg,placeAt_port,pull_full] using! h.slide ha
  fee := Eventually.of_forall (h.q _)

lemma chase_right (ha : 0 ≤ a) : Chase x ((M a).placeAt a) (send a id) (a*r) := by
  simpa only [placeAt_placeAt,neg_add_cancel,placeAt_zero,shift_send,zero_add]
    using (h.chase ha).placeAt a

lemma move (ha : 0 ≤ a) (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    x.price v (send a id + shift a T) = x.price v T + a*r := by
  rw [(h.chase_right ha).price h.stock.roll ((h.roll a).placeAt a)
    v good_send ((good_shift _).mpr hT),
    (h.roll a).placeAt_price _ _ hT,h.price _ _ hT]

lemma entropy : x.e = r := by
  simpa [h.stock.roll.cold_zero] using! h.move zero_le_one .cold good_zero

lemma ready (b : x.Behind) : x.Ready :=
  ⟨h.stock,b,M,h.entropy.symm ▸ h⟩

end Mobile

lemma Ready.move (hx : x.Ready) (ha : 0 ≤ a) (v : Flavor K)
    {T : Config S K α} (hT : T.Good) :
    x.price v (send a id + shift a T) = x.price v T + a*x.e :=
  hx.mobile.choose_spec.move ha v hT

lemma Rail.mobile (h : Rail x M r)
    (g : ∀ a, 0 ≤ a → Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r)) :
    Mobile x M r :=
  ⟨h,fun ha => by simpa only [trial_cfg,placeAt_port,pull_full] using! (g _ ha).recover⟩

lemma Stock.rail (hx : x.Stock) : Rail x (fun _ => x) 0 :=
  ⟨rfl,hx.onto,fun _ => hx.toPulse,fun _ => hx.ported,fun _ _ => hx.joined,
   fun ht _ => hx.hom.scaled ht, by simp⟩

lemma mobile_unit : Mobile (unit C) (fun _ => unit C) 0 := by
  refine ⟨stock_unit.rail, fun ha => Eventually.of_forall fun s => ?_⟩
  simp only [unit_shot,Shot.cfg_zero,map_zero]
  exact (RD.holds (fun _ _ _ => Subsingleton.elim ..)).cert

lemma ready_unit : (unit C).Ready :=
  mobile_unit.ready behind_unit

variable [Finite Ω'] [Nonempty Ω']
variable {y : Reel C Ω' β} {N : ℝ → Reel C Ω' β} {r' : ℝ}

lemma Iso.rail {e E} (i : x.Iso y e E) (j : ∀ a, (M a).Iso (N a) e E)
    (h : Rail y N r) :
    Rail x M r where
  zero := by rw [(j 0).eq_rename,h.zero]; exact i.eq_rename.symm
  onto := i.onto h.onto
  pulse a := (j a).pulse (h.pulse a)
  ported a := (j a).ported (h.ported a)
  joined a b := (j a).joined (j b) (j _) (h.joined a b)
  scaled ht a := (j a).scaled (j _) (h.scaled ht a)
  q a s := by rw [(j a).shot,i.shot]; exact h.q a s

lemma Iso.mobile {e E} (i : x.Iso y e E) (j : ∀ a, (M a).Iso (N a) e E)
    (h : Mobile y N r) :
    Mobile x M r := by
  refine (i.rail j h.toRail).mobile fun a ha => ?_
  have t := (i.placeAt _).chase (j a) (h.chase ha)
  rwa [pull_full, send_inj e.injective] at t

lemma Iso.ready {e E} (i : x.Iso y e E) (hy : y.Ready) : x.Ready := by
  obtain ⟨L,h⟩ := hy.mobile
  exact (i.mobile (fun _ => rename_iso _ e E) h).ready (i.behind hy.behind)

lemma Rail.prod (h : Rail x M r) (k : Rail y N r') :
    Rail (x.prod y) (fun a => (M a).prod (N a)) (r+r') where
  zero := by rw [h.zero,k.zero]
  onto := h.onto.prodMap k.onto
  pulse a := (h.pulse a).prod (k.pulse a)
  ported a := (h.ported a).prod (k.ported a)
  joined a b := (h.joined a b).prod (k.joined a b)
  scaled ht a := (h.scaled ht a).prod (k.scaled ht a)
  q a s := by simp only [prod_shot,Shot.q_prod,h.q,k.q,mul_add]; abel

lemma Mobile.prod (h : Mobile x M r) (k : Mobile y N r') :
    Mobile (x.prod y) (fun a => (M a).prod (N a)) (r+r') := by
  refine (h.toRail.prod k.toRail).mobile fun a ha => ?_
  rw [placeAt_prod,mul_add]
  exact ((h.chase ha).prod (k.chase ha)).change (match_prod ..)

lemma Ready.prod (hx : x.Ready) (hy : y.Ready) : (x.prod y).Ready :=
  (hx.mobile.choose_spec.prod hy.mobile.choose_spec).ready (hx.behind.prod hy.behind)

/-- Movement of second component, in presence of arbitrary spectator. -/
lemma Roll.move_snd (hx : x.Roll) (hy : y.Ready)
    (ha : 0 ≤ a) (v : Flavor K)
    {T : Config S K (α × β)} (hT : T.Good) :
    (x.prod y).price v (send a Prod.snd + T) =
      (x.prod (y.placeAt a)).price v T + a*y.e := by
  obtain ⟨L,h⟩ := hy.mobile
  have k := (Chase.refl x).prod (h.chase_right ha)
  rw [Config.prod,map_zero,zero_add,pull_full,zero_add] at k
  have r := hx.prod ((h.roll a).placeAt a)
  have p := hx.prod (hy.roll.placeAt a)
  rw [k.price (hx.prod hy.roll) r v good_send hT]
  congr 1
  exact le_antisymm
    (p.reaches_le r (hx.reaches.prod ((h.out a).placeAt a)) _ hT)
    (r.reaches_le p (hx.reaches.prod ((h.back a).placeAt a)) _ hT)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

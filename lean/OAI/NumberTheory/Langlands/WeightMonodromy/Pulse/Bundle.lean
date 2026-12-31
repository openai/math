module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Beam
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Glow
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Segment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lit

/-!
# Bundling and unbundling

A packet is an array of literals with beam types. For pairwise
disjoint sectors the sum can be read just like each component,
for scalar readings and jet readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT NumberField Filter Analysis.Langlands.Square

variable {ι : Type} {R : Type}

def Packet (W : Web) (s : Set ℕ) (r : ι → Cut) (x : ι → Ω → R) : Prop :=
  ∀ j, Beam W s (r j) (x j)

namespace Packet

variable {W : Web} {s t : Set ℕ} {r : ι → Cut} {x : ι → Ω → R}

lemma mono (h : Packet W s r x) (hst : s ⊆ t) : Packet W t r x :=
  fun j => (h j).mono hst

lemma uses [Finite ι] (h : Packet W s r x) :
    Uses s (fun a j => x j a) :=
  ReadsOnly.pi (fun j => (h j).uses)

lemma map {S : Type} (h : Packet W s r x) (e : R → S) :
    Packet W s r (fun j a => e (x j a)) :=
  fun j => (h j).map e

lemma typed (h : Packet W s r x) (i) (m : Model (W.B i)) :
    ∀ j, m.TypeOn (r j) (x j) :=
  fun j => (h j).typed i m

variable [AddCommGroup R]

lemma uses_sum [Fintype ι] (h : Packet W s r x) : Uses s (∑ j, x j) := by
  rw [show (∑ j, x j) = fun a => ∑ j, x j a from funext fun a => Finset.sum_apply ..]
  exact h.uses.map (fun f => ∑ j, f j)

variable [Calibrated W]

lemma add {y} (hx : Packet W s r x) (hy : Packet W s r y)
    (hr : ∀ j, Region (r j)) :
    Packet W s r (x+y) :=
  fun j => (hx j).add (hy j) (hr j)

lemma sub {y} (hx : Packet W s r x) (hy : Packet W s r y)
    (hr : ∀ j, Region (r j)) :
    Packet W s r (x-y) :=
  fun j => (hx j).sub (hy j) (hr j)

lemma zero : Packet W s r (0 : ι → Ω → R) :=
  fun _ => Beam.zero

end Packet

structure Separate (r : ι → Cut) : Prop where
  region (j) : Region (r j)
  disjoint : Pairwise (fun i j => Disjoint (r i) (r j))

namespace Separate

variable [Fintype ι] {r : ι → Cut}
    {B : Bank} {m : Model B} {H : ℝ}

section

variable [AddCommGroup R] [Meter B] {x : ι → Ω → R}

lemma residual (hr : Separate r) (hx : ∀ j, m.TypeOn (r j) (x j))
    (hH : 0 ≤ H) (j) :
    Flame m (r j) H ((∑ i, x i) - x j) := by
  classical
  rw [← Finset.sum_erase_eq_sub (h := Finset.mem_univ j)]
  apply Flame.sum
  intro i hi
  exact (Flame.off (hx i) (hr.region i).meas hH).narrow (hr.region i).meas.compl
    (hr.region j).meas (hr.disjoint (Finset.mem_erase.mp hi).1).le_compl_left hH

lemma warm [Reflect R] (hr : Separate r) (hx : ∀ j, m.TypeOn (r j) (x j))
    (hH : 0 ≤ H) (h : Warm m H (∑ j, x j)) (j) :
    Warm m H (x j) := by
  have e := (h.flame (hr.region j).meas hH).sub (hr.residual hx hH j)
  rw [sub_sub_cancel] at e
  exact (e.fill (hr.region j).meas hH (hx j)).warm

lemma warm_iff [Reflect R] (hr : Separate r) (hx : ∀ j, m.TypeOn (r j) (x j))
    (hH : 0 ≤ H) :
    Warm m H (∑ j, x j) ↔ ∀ j, Warm m H (x j) :=
  ⟨hr.warm hx hH, fun h => Warm.sum (fun j _ => h j)⟩

end

variable [Fine B]
variable {p : ℕ} [Fact p.Prime] {K : GField} {S : Slots B.geo K} {σ : K →+* Cp p}
  {x : ι → Ω → 𝓞 K} {J : Band K.G} {n : ℕ}

lemma box (hr : Separate r) (hx : ∀ j, m.TypeOn (r j) (x j))
    (a : S.Active B σ)
    (h : m.Ear (S.box J Set.univ n H) (∑ j, x j)) (j) :
    m.Ear (S.box J Set.univ n H) (x j) := by
  apply a.full_box (hr.region j).meas (hx j)
  have hl : S.box J (r j) n H ≤ S.box J Set.univ n H :=
    a.box_mono' le_rfl (Eventually.of_forall (fun _ _ => trivial)) le_rfl le_rfl
  have hf := (hr.residual hx (le_max_right H 0) j).ear (a.lit J (hr.region j).meas n H)
  simpa only [sub_sub_cancel] using ear_sub (h.mono hl) hf

lemma step {t : ℕ → ℝ} (hr : Separate r) (hx : ∀ j, m.TypeOn (r j) (x j))
    (a : S.Active B σ)
    (h : m.Ear (S.step J Set.univ n t) (∑ j, x j)) (j) :
    m.Ear (S.step J Set.univ n t) (x j) := by
  have hz : Warm m 0 (x j) := by simpa [patch] using hx j 0 le_rfl
  rw [Model.ear_step hz]
  exact fun i hi => hr.box hx a (h.mono (Slots.le_step hi)) j

end Separate

variable [Fintype ι] {K : GField} {W : Web} [Calibrated W] {r : ι → Cut} {s : Set ℕ}

lemma fresh_packet (R : Type) [AddCommGroup R] [Finite R]
    (hr : Separate r) (hs : s.Infinite) :
    ∃ x : ι → Ω → R, Packet W s r x ∧
      ∀ H, 0 ≤ H →
      price W.δ (fun m : Model (W.B W.z) => Warm m H (∑ j, x j)) =
        (∑ j, ω.real (r j)) * Real.log (Nat.card R) * chi W.δ H := by
  obtain ⟨t,ht,hi,hd⟩ := split_many hs ι
  choose x hx using fun j => Bright.fresh (W := W) (hr.region j) R (hi j).nonempty
  have px : Packet W s r x := fun j => (hx j).toBeam.mono (ht j)
  refine ⟨x,px,fun H hH => ?_⟩
  let C (j) (m : Model (W.B W.z)) := Warm m H (x j)
  have eq : (fun m => Warm m H (∑ j, x j)) = (fun m => ∀ j, C j m) := by
    funext m; exact propext (hr.warm_iff (px.typed W.z m) hH)
  have hC : ∀ j, UsesCtx (t j) (C j) := fun j => Warm.usesCtx (hx j).uses
  rw [eq, price_all W.nonneg hd hC, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => (hx j).heat_price hH)

/-- Fresh integral packet just one p-power alphabet per sector.
Reading the sum through precision also yields individual readings
of all digits, even of the lifts. -/
structure Frost (W : Web) (s : Set ℕ) (r : ι → Cut) (n : ℕ)
    (x : ι → Ω → 𝓞 K) : Prop where
  packet : Packet W s r x
  reveal {H : ℝ} (hH : 0 ≤ H) (i) (m : Model (W.B i))
    (h : Warm m H (digits W.p n (∑ j, x j))) (j) : Warm m H (x j)
  worth {H : ℝ} (hH : 0 ≤ H) :
    price W.δ (fun m : Model (W.B W.z) => Warm m H (digits W.p n (∑ j, x j))) =
      (∑ j, ω.real (r j)) * bill W K H n

lemma frost (hr : Separate r) (hs : s.Infinite) {n w}
    (v : Word K W.p n → 𝓞 K) (e : Function.RightInverse v (red K W.p n)) (f : Fits v w) :
    ∃ x : ι → Ω → 𝓞 K, Frost W s r n x ∧ ∀ j, Fits (x j) w := by
  obtain ⟨y,py,hy⟩ := fresh_packet (W := W) (Word K W.p n) hr hs
  let x := fun j a => v (y j a)
  have dig : digits W.p n (∑ j, x j) = ∑ j, y j := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => funext fun a => e (y j a))
  refine ⟨x,⟨py.map v,?_,?_⟩,fun j a => f _⟩
  · intro H hH i m h j
    rw [dig] at h
    exact (hr.warm (py.typed i m) hH h j).map v
  · intro H hH
    rw [dig,hy H hH,word_card,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
      bill, Web.L,mul_assoc]

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-!
# Padding

Coupon upgrades a marker at specified fee to a reading of the
fresh pad through precision n. In the zoom, this also recovers
scalar readings on the individual pad lifts from each drive.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Analysis.Langlands.Square

variable {K : GField} {W : Web}

def markerDeal (g : Target W K) (x : Ω → 𝓞 K) (fee : ℝ) :=
  Deal.plain (W := W) (mark g x) (fee + (g W.z).fee W.δ)

variable [FineWeb W] {g : Target W K}
    {x : Ω → 𝓞 K} {s t : Set ℕ} {w f : ℝ}

def UniformFee (g : Target W K) : Prop :=
  ∀ i, (g i).fee W.δ = (g W.z).fee W.δ

lemma Quote.good (h : Quote g w f) (hf : UniformFee g)
    (hx : Uses s x) (wx : Fits x w) :
    (markerDeal g x f).Good s := by
  obtain ⟨_,le,buy⟩ := h x (hx.mono (Set.subset_univ _)) wx
  refine Deal.good_plain (fun i => UsesCtx.ear hx) buy (fun i E hE => add_le_add le ?_)
  rw [← hf i]
  exact sub_le_iff_le_add'.mpr (price_buy W.nonneg hE hx (fun _ h h' => ⟨h,h'⟩))

variable {ι : Type} [Fintype ι] {r : ι → Cut}
  {n : ℕ} {y : ι → Ω → 𝓞 K}

lemma Quote.pad (h : Quote g w f) (hf : UniformFee g)
    (hst : s ⊆ t) (hx : Uses t x) (wx : Fits x w)
    {H : ℝ} (hH : 0 ≤ H)
    (hy : Frost W (t \ s) r n y)
    (eq : digits W.p n x = digits W.p n (∑ j, y j))
    (fit : g W.z ≤ depth (W.B W.z) K W.p n H) :
    ∃ d : Deal W,
      d.Step s t (f + (1-∑ j, ω.real (r j)) * bill W K H n) ∧
      d.ask = mark g x ∧
      ∀ m, d.pool m → ∀ j, Warm m H (y j) := by
  let C := fun m : Model (W.B W.z) => Warm m H (digits W.p n (∑ j, y j))
  have hC : UsesCtx (t \ s) C := Warm.usesCtx (hy.packet.uses_sum.map _)
  let fee := bill W K H n - (g W.z).fee W.δ
  let d := (markerDeal g x f).upgrade C fee
  have gd : d.Good t := by
    refine (h.good hf hx wx).upgrade (hC.mono Set.sdiff_subset) ?_
    intro E hE he
    exact sub_le_iff_le_add'.mpr <| price_depth hH hE hx fit he
      (fun _ h h' => ⟨h, by rw [eq] at h'; exact h'⟩)
  refine ⟨d, ⟨hst, gd, ?_⟩, rfl, fun m hm => hy.reveal hH _ _ hm.2⟩
  refine earn_decouple hC gd ?_ (fun _ hm _ => hm.2)
  have hp : price W.δ C = _ := hy.worth hH
  rw [hp, show d.budget = f + (g W.z).fee W.δ + fee by rfl]
  unfold fee
  exact le_of_eq (by ring)

open Real hiding Angle

/-- Add pads to an array divisible by p^n, paying a single quoted
fee at size enlarged by bundling across sectors. -/
lemma Quote.add_pad {u H} (h : Quote g (w+1+u) f)
    (hf : UniformFee g) (hH : 0 ≤ H)
    (fit : g W.z ≤ depth (W.B W.z) K W.p n H)
    (hst : Space s t) (hr : Separate r)
    (hy : Packet W s r y) (wy : ∀ j, Fits (y j) w)
    (eq : ∀ j, digits W.p n (y j) = 0)
    {v} (rep : Reps K W.p n v) (le : v ≤ w) (cnt : Nat.card ι ≤ exp u) :
    ∃ (z : ι → Ω → 𝓞 K) (d : Deal W),
      Packet W t r z ∧ (∀ j, Fits (z j) v) ∧
      d.Step s t (f + (1-∑ j, ω.real (r j)) * bill W K H n) ∧
      d.ask = mark g (∑ j, (y j + z j)) ∧
      ∀ m, d.pool m → ∀ j, Warm m H (z j) := by
  obtain ⟨e,he,we⟩ := rep
  obtain ⟨z,hz,wz⟩ := frost (W := W) hr hst.inf e he we
  have pz := hz.packet.mono Set.sdiff_subset
  have px := (hy.mono hst.st).add pz hr.region
  let x := ∑ j, (y+z) j
  have wx : Fits x (w+1+u) := Fits.sum
    (fun j _ => (wy j).add ((wz j).mono le))
    (by rw [Finset.card_univ,← Nat.card_eq_fintype_card]; exact cnt)
  have ed : digits W.p n x = digits W.p n (∑ j, z j) := by
    rw [show x = (∑ j, y j) + ∑ j, z j from Finset.sum_add_distrib, map_add, map_sum,
      Finset.sum_eq_zero (fun j _ => eq j), zero_add]
  obtain ⟨d,hd⟩ := h.pad hf hst.st px.uses_sum wx hH hz ed fit
  exact ⟨z,d,pz,wz,hd⟩

/-- Compose quotes for a finite join of targets. -/
lemma Quote.sup {α : Type*} {I : Finset α} {g : α → Target W K} {f : α → ℝ}
    (h : ∀ j ∈ I, Quote (g j) w (f j)) :
    Quote (fun i => I.sup (fun j => g j i)) w (∑ j ∈ I, f j) := by
  intro x hx wx
  have key : mark (fun i => I.sup (fun j => g j i)) x =
      fun i m => ∀ j ∈ I, mark (g j) x i m := by
    funext i m
    exact propext (Model.ear_finset_sup _ _ (m.tap_zero hx))
  rw [key]
  exact CanBuy.sum (fun j hj => h j hj x hx wx)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

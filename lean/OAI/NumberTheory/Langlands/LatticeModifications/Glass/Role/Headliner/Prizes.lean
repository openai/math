module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater.Raffle
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Adagio

/-!
# Hunt raffle payment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

variable {o : h.Staff} {T : X.Tickets b h.Seat}

open Theater Singer
variable {W : Directory o d} {q : Hunt Z}
  {cost : ∀ i, W.roll.L i → ℝ}

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma pay {c n x e w m t o : ℝ}
    (n0 : 0 < n) (x0 : 0 < x) (e0 : 0 < e) (w0 : 0 < w)
    (deal : c/n ≤ e * (o * x * w))
    (m0 : 0 ≤ m) (win : o * m ≤ t) :
    c * m ≤ (n*x) * (e*w) * t := by
  rw [div_le_iff₀ n0] at deal
  calc
    _ ≤ (e * (o*x*w)*n)*m := mul_le_mul_of_nonneg_right deal m0
    _ = (n*x) * (e*w) * (o*m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left win (by positivity)

lemma prize (s : Headliner d c o T) (lu : Lucky W c q cost)
    (vary : h.Slower c) (hc : ∀ i x, 0 ≤ cost i x)
    {coin} (ok : Par U (X.buck b) coin) :
    ∀ᶠ i in U.f,
      coin i * ∑ x ∈ W.lucky (lu.room i), cost i x ≤
        (d.right.piece b X N c).unit i *
          ((d.right.piece b X N c).amount * h.grain d i) *
          ((1+d.Q.ε) * weight (Fintype.card (Ax S)) q.s) *
          ∑ x, cost i x := by
  have more : 1 < 1+d.Q.ε := lt_add_of_pos_right _ d.Q.toDrill.pos
  have ord := (ok.symm.trans s.par).lim.eventually_lt
    ((odds_limit W.lead s.admitted vary d q).const_mul (1+d.Q.ε))
    (by simpa using more)
  filter_upwards [ord, lu.win] with i deal win
  rw [d.right.portion_eq s.admitted]
  exact pay (s.par.right i) (portion_pos W.lead s.admitted d.right i)
    (zero_lt_one.trans more)
    (Finset.prod_pos fun k _ => Day.levy_pos _ (q.pos k))
    deal.le (Finset.sum_nonneg fun _ _ => hc ..) win.accept

section

variable (lu : Lucky W c q cost)

def search (z : Z → ℝ) : h.Wave := fun k => {
    crowd := fun i => lu.room i k
    t := fun _ _ => 0
    g := fun _ _ => z k
  }

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma search_lit (z : Z → ℝ) (hz : ∀ k, z k ∈ d.book.keys.notes) :
    (search lu z).Lit d.book c (c.tint z) := by
  intro k
  refine ⟨z k, ⟨?_, Eventually.of_forall fun _ _ _ =>
    ⟨d.book.zero, hz k, zero_add _⟩⟩, fun _ ha => c.play z k ha⟩
  apply Hall.house_of (d.right.ratio_pos (q.pos k))
  filter_upwards [lu.win] with i win
  exact ⟨win.books k, fun x hx j => (win.count k x hx j).le⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma search_play : (search lu q.s).Playing c d.right.ratio := by
  intro k
  filter_upwards [lu.win] with i win
  exact fun x hx => ⟨q.pos k, win.count k x hx⟩

lemma batch_eq (T : X.Tickets b h.Seat)
    (z : Z → ℝ) :
    ∀ᶠ i in U.f,
      dunk (v.width i * d.right.slide) ((search lu z).batch c T i) =
        (d.right.piece b X N c).batch (d.tempo v) (gentleTag T W c)
          (fun i => W.lucky (lu.room i)) z i := by
  filter_upwards [lu.win] with i win
  change dunk _ ((lu.room i).seats.sup fun x => T i x (c.tint 0) (c.tint z)) = _
  rw [← lucky_image W _ win.seats, Finset.sup_image, dunk, push_sum,
    show c.tint 0 = 0 from voice_zero _, ← Day.tempo_x]
  rfl

end

lemma gentle (s : Headliner d c o T) (W : Directory o d)
    (vary : h.Slower c)
    {coin} (ok : Par U (X.buck b) coin) :
    (d.right.piece b X N c).Gentle (d.tempo v) (Fintype.card (Ax S))
      d.Q (h.grain d) coin (W.scale c) (gentleTag T W c) where
  cal := s.calibrated d.right W
  tiles := s.gentle_tiles W ok
  debt := s.debt W ok
  select q hq cost hc := by
    obtain ⟨lu⟩ := Theater.lucky W s.admitted vary hq cost hc
    exact ⟨fun i => W.lucky (lu.room i),
      s.fire.lift d.right s.site (fun k => (q.pos k).le)
        (search_lit lu q.s (Repertoire.select _ hq)) (search_play lu)
        (batch_eq lu T _),
      fun z hz => s.fire.dock d.right s.site (q.good _ hz)
        (search_lit lu z (Repertoire.paid _ hq hz))
        (batch_eq lu T _),
      s.prize lu vary hc ok⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner

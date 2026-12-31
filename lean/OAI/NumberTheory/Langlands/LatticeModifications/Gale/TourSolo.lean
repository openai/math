module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourLead
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourMotor
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead

/-!
# Auxiliary course

Single dual reversed edge.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {r A : ℝ}

namespace Solo

variable {n : ℕ} (m : ℕ)

def rest : Route p n Unit Unit := { Route.nil with ender := Move.twist (- (m : ℤ)) }

def lane : Bool → Route p n Unit Unit
 | false => rest m
 | true => ((rest m).cons ()).map Move.dual

def code (b : Bool) : Code p n Unit Unit Unit := ⟨fun _ => lane m b, [()]⟩

variable (p n) (b : Bool)

lemma ask (φ) : (code (p := p) (n := n) m b).ask φ = if b then φ () else 0 := by
  simp only [code, Code.ask, tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  cases b
  · rfl
  · rw [lane, Route.ask_map, Route.ask_cons]
    change 1 * (φ () + 0) = φ ()
    rw [one_mul, add_zero]

lemma license (N j) : (code (p := p) (n := n) m b).License (drum p m j N) N where
  nodup := by simp [code]
  full i := by simp [code]
  size := by
    have e : (lane (p := p) (n := n) m b).size ≤ 1 := by
      cases b
      · exact Nat.zero_le _
      · exact le_rfl
    simp only [code, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil, drum]
    have t : 0 < (m + 1) * (j + 1) := by positivity
    omega
  rate := by
    have e : (lane (p := p) (n := n) m b).rate ≤ 1 := by
      cases b
      · exact zero_le_one
      · rw [lane, Route.rate_map, Route.rate_cons]
        exact (show (1 : ℝ) * (1 + 0) ≤ 1 by norm_num)
    simp only [code, tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, drum]
    linarith
  slow := by
    have f : (rest (p := p) (n := n) m).ender.rate = shrink p m := by
      change (p.val : ℝ) ^ (-(m : ℤ)) = _
      rw [zpow_neg, zpow_natCast, shrink, inv_pow]
    have e : (lane (p := p) (n := n) m b).ender.rate = shrink p m := by
      cases b
      · exact f
      · exact (one_mul _).trans f
    simp only [code, tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, drum, e]
    exact mul_le_mul_of_nonneg_left (by linarith [shrink_nn p m]) (by positivity)

variable {p n} (x : Load p n Unit Unit)

lemma rest_walk (h : x.tails = Tails.blank) (u) :
    (rest m).Walk x u u := by
  apply Route.Walk.ender (R := Route.nil) _ h
  rw [Route.walk_nil, h]
  exact Post.Trail.nil _

abbrev base : Lat p n Unit := Coset.mk _ 1

def place (b : Bool) (a : Lat p n Unit) : Lat p n Unit :=
  if b then a.coDual else base

lemma walk (h : x.tails = Tails.blank) (d : (x.key ()).dst = base) :
    (lane m b).Walk x (place b (x.key ()).src) base := by
  cases b
  · exact rest_walk m x h _
  · have t : ((rest m).cons ()).Walk x (x.key ()).src base := by
      rw [Route.walk_cons, d]; exact ⟨rfl, rest_walk m x h _⟩
    have e : Move.dual.lat base = (base : Lat p n Unit) := by
      change (Coset.mk _ 1).coDual = _
      rw [Coset.coDual_mk, map_one]
    rw [← e]
    exact t.map Move.dual

lemma gleam : Gleam X (fun _ => (base : Lat p n Unit)) :=
  ⟨fun _ => 1, Sheet.constant _, fun _ => rfl⟩

end Solo

namespace Song
variable (s : Song l) (i : S.clock.Aux) (m : ℕ)
abbrev solo : Song l := { s with b := some i }

namespace Extra

abbrev reads (w : (s.solo i).Index) := s.profile.active i w

def course : (s.solo i).Course Unit where
  code w := Solo.code m (reads s i w)
  load x := ⟨fun _ => (x.face (.inr i)).rev, Tails.blank⟩
  dest _ _ _ := Solo.base

lemma here (w : (s.solo i).Index) (x : s.Site) :
    (s.solo i).home w x () =
      Solo.place (reads s i w) (x.string.aux i) := by
  have h : s.q.Presents x.plate x.string := s.q.presents_plate _ _
  change Coset.mk _ (fun _ : Unit =>
    if reads s i w then MGL.contragredient (x.plate.aux i) else 1) = _
  cases reads s i w
  · rfl
  · rw [← h.aux]
    rfl

lemma value {x} (hx : Card.Legal x W) :
    ((course s i m).load x).value () = -x.volt (.inr i) := by
  change (x.face (.inr i)).rev.volt = -(x.face (.inr i)).volt
  exact (hx.face _).volt_rev

lemma estimate (φ) (ξ : S.clock.Panel → ℝ) (h : φ () = -ξ (.inr i)) :
    (course s i m).net φ = (s.solo i).bill ξ := by
  have e (w) : ((course s i m).code w).ask φ =
      if reads s i w then -ξ (.inr i) else 0 := by
    rw [← h]
    exact Solo.ask ..
  unfold Course.net
  simp_rw [e]
  refine (s.q.shape.jump_aux (p := p) (d := s.d) (s := s.side) i (-ξ (.inr i))).trans ?_
  simp [bill, voice, ClockData.vote, ClockData.reads, Fintype.sum_sum_type]

lemma runs (hw : W.Ok) :
    (course s i m).Runs (drum p m (legCount S) W.N) W where
  license w := Solo.license ..
  legal h := ⟨fun _ => (h.face _).rev, Tails.blank_legal hw.P.1⟩
  walk h w := by
    rintro ⟨⟩
    rw [here]
    exact Solo.walk _ _ ((course s i m).load _) rfl rfl
  bare h := ⟨fun _ => (h.face _).rev, rfl⟩
  flat _ _ _ := rfl
  link hr _ _ h := ⟨fun _ => (h.face _).rev, Tails.blank_link hr.1⟩
  lit h := ⟨fun _ => (h.face _).rev, Tails.blank_lit⟩
  dest _ _ _ := Solo.gleam
  estimate hr x y hx hy _ := by
    rw [estimate _ _ _ _ (y.volt - x.volt), sub_self, abs_zero]
    · exact div_nonneg (mul_nonneg hw.err.le hr.1) (by norm_num)
    · rw [Pi.sub_apply, Pi.sub_apply, value _ _ _ hx, value _ _ _ hy]; ring

end Extra

variable {s m}

/-- Spiral routes on horizon pieces, for either kind of job. -/
theorem proper (hw : W.Ok) (hd : s.Ready) (ha : s.Soft W m A) :
    s.Proper W m := by
  obtain ⟨q, c, d, _|i, u⟩ := s
  · exact ⟨_, _, Lead.runs (s := ⟨q, c, d, none, u⟩) hd ha⟩
  · exact ⟨_, _, Extra.runs (⟨q, c, d, none, u⟩ : Song l) i m hw⟩

end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale

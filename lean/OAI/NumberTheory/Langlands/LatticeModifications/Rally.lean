module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender

/-!
# Rallying ordinary offers

Core format for comparing ordinary eligibility through missions.
Suppose we can force all poses at a site by raw ledger readings
that also compare with a second site. Then a raw answer *hitting*
at that second site also hits at the first.

Here is the criterion for an era. It deliberately has weak quantifiers.
First, we just need to know that every answer hitting **all** offered
era-sequences also hits in the mission. Second, while the offer should
be common to both sites, this means that the raw cut through either
mission should have little-o outgoing gap (sample units) to some
pose in some tier; the actual poses can be different.

This file sets up the interface and hit-transfer. Self-transfer
with these weak quantifiers is also enough to construct winners, via
a certain penalized rank maximization. See later files.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}

abbrev Bid (S : FieldSetup F) (T : I → WireSys B.N) (w : I → Sigils) :=
  ∀ i, B.Cuts S (T i) (w i)

def Hails (U : UFrame I) {w : I → Sigils} (d x : Bid S T w) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, gap (d i) (x i) ≤ ε * (w i).mass

namespace Mission.Run

variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {r : Run T o l y} {U : UFrame I} {w : I → Sigils}

def Leans (r : Run T o l y) (U : UFrame I) {w : I → Sigils} (p q : r.Actual w) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (r.during U).f,
    gap (p j) (q j) ≤ ε * (w j.1).mass

lemma Leans.trans {p q z : r.Actual w}
    (a : r.Leans U p q) (b : r.Leans U q z) : r.Leans U p z := by
  intro ε he
  filter_upwards [a _ (half_pos he),b _ (half_pos he)] with _ a b
  exact (gap_triangle ..).trans ((add_le_add a b).trans_eq (by ring))

namespace Works

variable (h : r.Works U)
include h

lemma hails_iff {x d : Bid S T w} {q p : r.Actual w}
    (hx : r.Takes U x q) (hd : r.Takes U d p) :
    Hails U d x ↔ r.Leans U p q := by
  constructor
  · intro e ε he
    filter_upwards [h.gap hd hx (fun i => mul_pos (half_pos he) (w i).mass_pos),
      (r.down U).tendsto.eventually (e _ (half_pos he))] with j g k
    change Langlands.gap (d j.1) (x j.1) ≤ _ * (w j.1).mass at k
    linarith [(abs_lt.mp g).2]
  · intro e ε he
    have g : ∀ᶠ j in (r.during U).f, Langlands.gap (d j.1) (x j.1) ≤ ε * (w j.1).mass := by
      filter_upwards [h.gap hd hx (fun i => mul_pos (half_pos he) (w i).mass_pos),
        e _ (half_pos he)] with j g k
      linarith [(abs_lt.mp g).1]
    filter_upwards [U.eventually_bind.mp g] with i hi
    exact hi.exists.choose_spec

end Works

variable [VelocityKit.{0}]

def Offered (r : Run T o l y) (U : UFrame I) {w : I → Sigils} (d : Bid S T w) : Prop :=
  ∃ p, r.Takes U d p ∧
    ∃ m, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (r.during U).f,
      ∃ z ∈ Terrain.rects o (r.site j) (w j.1) m, gap (p j) z ≤ ε * (w j.1).mass


abbrev Holds (r : Run T o l y) (U : UFrame I) {w : I → Sigils} (q : r.Actual w) :=
  Ordinary.Hits (r.during U) (fun j => (w j.1).mass)
    (fun j => Terrain.rects o (r.site j) (w j.1)) q

lemma holds_iff (r : Run T o l y) (U : UFrame I) (t : Terrain l y) (z : I → Badge → ℕ)
    (A : Badges) (q : r.Actual (fun i => A.withZoom (z i))) :
    r.Holds U q ↔ r.Hits U t z A q := by
  unfold Hits cap land
  rw [funext (Terrain.prize_mass _ _ _ _ _),
    funext (fun j => funext (Terrain.inbox_eq o r.site t (r.zoom z) A j))]
  rfl


lemma Works.hails (h : r.Works U) {d x : Bid S T w} (hd : r.Offered U d)
    {q : r.Actual w} (hq : r.Takes U x q) (e : r.Holds U q) :
    Hails U d x := by
  obtain ⟨p,hp,m,g⟩ := hd
  apply (h.hails_iff hq hp).mpr
  intro ε he
  filter_upwards [g _ (half_pos he),e m _ (half_pos he)] with i a b
  obtain ⟨z,hz,f⟩ := a
  exact (gap_triangle ..).trans ((add_le_add f (b z hz)).trans_eq (by ring))

def Rallies (r : Run T o l y) (U : UFrame I) (w : I → Sigils)
    (oks : Bid S T w → Prop := fun _ => True) : Prop :=
  ∀ x, (∀ d, r.Offered U d → oks d → Hails U d x) →
    ∀ q, r.Takes U x q → r.Holds U q

variable {oks : Bid S T w → Prop}

lemma Rallies.mono (k : r.Rallies U w oks) {bet}
    (e : ∀ d, oks d → bet d) : r.Rallies U w bet :=
  fun x hx => k x fun d hd ok => hx d hd (e d ok)

variable {o' : Outpost B} {l' : S.Scope o'.p} {y' : ℕ → S.QuakeShape} {s : Run T o' l' y'}


lemma Rallies.transfer (k : r.Rallies U w (s.Offered U))
    (h : s.Works U) {x : Bid S T w}
    (e : s.Holds U (s.lifted x)) :
    ∀ q, r.Takes U x q → r.Holds U q :=
  k x fun _ _ g => h.hails g (h.takes _) e

lemma Rallies.earns {A : Badges} {z : I → Badge → ℕ}
    (k : r.Rallies U (fun i => A.withZoom (z i)) (s.Offered U))
    (h : r.Works U) (g : s.Works U)
    (t : Terrain l y) {t' : Terrain l' y'} {x} (e : s.Earns U t' z A x) :
    r.Earns U t z A x :=
  (r.holds_iff ..).mp
    (k.transfer g ((s.holds_iff U t' z A _).mpr e) _ (h.takes x))

/-- Realign an actual test with a remote offer. -/
structure Rises (r : Run T o l y) (U : UFrame I) {w : I → Sigils}
    (p : r.Actual w) (d : Bid S T w) : Prop where
  offered : r.Offered U d
  lifts : ∃ q, r.Takes U d q ∧ r.Leans U p q


lemma rises {p q : r.Actual w} {d : Bid S T w} (hq : r.Takes U d q)
    (a : r.Leans U p q) (b : r.Leans U q p)
    (m : ℕ) (h : ∀ᶠ j in (r.during U).f,
      p j ∈ Terrain.rects o (r.site j) (w j.1) m) :
    r.Rises U p d where
  offered := by
    refine ⟨q,hq,m,fun ε he => ?_⟩
    filter_upwards [h,b ε he] with j x y using ⟨_,x,y⟩
  lifts := ⟨_,hq,a⟩


/-- Forcing criterion in actual data. -/
lemma Works.rallies (h : r.Works U)
    (k : ∀ q : r.Actual w, (∀ p d, r.Rises U p d → oks d → r.Leans U p q) → r.Holds U q) :
    r.Rallies U w oks := by
  intro x hx q hq
  apply k
  intro p d hd ok
  obtain ⟨z,hz,a⟩ := hd.lifts
  exact a.trans ((h.hails_iff hq hz).mp (hx _ hd.offered ok))

end Mission.Run
end OAI.NumberTheory.Langlands.LatticeModifications

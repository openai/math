module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Crossbar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Resize
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Using bins to transport delta ranges

Given the Era exchange apparatus `Tracks`, route poses paid
at one wing onto the other wing even through the yaw bumps.
The chamber fares satisfy slide transfer already in this Book.
Actual comparisons here are between image ranges at full aperture.
We deduce them from target-bin coverage on the base track
by naturality with the joint-epic bin maps.

In detail: for a fixed bracket with both wing poses targeting it
via neutral yaw, we want delta range (left, say) ≤ range right.
To test this it suffices to check after precomposing the left
delta move with each bin beta, since they jointly cover.
By naturality, these smaller tests are now a matter of base
payments targeting that bin. So all of them follow by coverage
of these paid images by images from the other wing, even in
sub-bins. This use of naturality relies on vertical arrows with
open brackets and earnings: we get them at the desired yaw
bumps via respective Stops.

Upstream, Gold will give the track runs from unary shape Flash.
Here we feed in that premise: the fixed prices on the given Book's
two ray positions, backed by the same chamber tolls.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

section

open PIT Peak Wall Rees Sleeve Gold
open scoped Ac

variable {R : Roster} {S : Wall.Shape R} {I : Type} {M : Machine I}
  {x y : Pod S M} {v : Arena S M} {H : Heart} {K : Type} [LE K]
  [Serre.Available.{0}]

/-- The range covered by this direction at full aperture. -/
def target (B : Bourse x y H K) (a : Bracket x y) (j : ℚ)
    (z : x.P.Yaw) (w : y.P.Yaw) (d : Bool) :=
  ((B.delta j).map (foldBack a z w d)).range

variable {B : Bourse x y H K} {p : Duo x y v} {P : High v} {C : Rees.Crown v}
  {h : ℚ}

lemma coverage {a : Bracket x y} {z : x.P.Yaw} {w : y.P.Yaw}
    (ok : B.Valid p P C)
    (j : Window h)
    (base : a.Open p h)
    (both : ∀ d, (strike a z w d).Open p h ∧ B.Earns p P h _ _ (foldBack a z w d))
    (d : Bool)
    (cross : ∀ k, Crossbar B a j z w (!d) k) :
    target B a j z w d ≤ target B a j z w (!d) := by
  have eq (d k) :
      fare B a j z w d k =
      B.beta j k (strike a z w d) ≫ₐ (B.delta j).map (foldBack a z w d) :=
    ok.natural j k (a := ⟨_,(both d).1⟩) (d := ⟨_,base⟩) ⟨_,(both d).2⟩
  rw [← Sb.ker_proj (target B a j z w (!d))]
  apply Mor.range_le_ker_iff.mpr
  apply ok.joint j ⟨_,(both d).1⟩
  intro k
  rw [Mor.seq_zero, ← Mor.seq_assoc, ← eq]
  apply Mor.range_le_ker_iff.mp
  rw [Sb.ker_proj]
  have ck := cross k
  unfold Crossbar at ck
  rw [Bool.not_not] at ck
  exact ck _ fun k' _ => by rw [eq]; exact Mor.range_seq_le _ _

def turnSeat (z : x.P.Yaw) (w : y.P.Yaw) (d : Bool) (t : Qty) : Seat x y :=
  { ground x y t with a := if d then 0 else z, b := if d then w else 0 }

section
omit [Serre.Available.{0}] [LE K]

lemma turn_ray (L : YawPair x y) (n : Bool → ℚ) (d : Bool) (t : Qty) :
    turnSeat (x:=x) (y:=y) (L.ray false (n false)) (L.ray true (n true)) d t =
      L.seat d t (n d) := by
  unfold YawPair.seat
  rw [steppe_eq]
  cases d <;> rfl

/-- Eligible for vertical folds at this aperture. -/
def Down (B : Bourse x y H K) (p : Duo x y v) (P : High v) (h : ℚ)
    (q : Seat x y) (t : Qty) (A : Batch M.N) :=
  (q.bracket A).Open p h ∧ B.Earns p P h (q.bracket A) ((ground x y t).bracket A) (Tape.id M A)

lemma down_ray {L : YawPair x y} {b : Bool} {u e : ℚ} {t : Qty} {earn}
    (stop : Stop B p P h e b (L.ray b) t u earn)
    {A m E c} (slot : Slot v.wharf.st A m t E c)
    {n} (r : Sleeve.Room e u n) :
    ((ground x y t).bracket (.word A E)).Open p h ∧
      Down B p P h (L.seat b t n) t (.word A E) :=
  ⟨(stop.rod slot).opened (u := 0) ⟨le_rfl, r.1.trans r.2⟩,
   (stop.rod slot).opened r, (stop.rod slot).down r le_rfl r.1⟩

end

def bumps (b : Bool) (u u' e : ℚ) (i : Bool) := if i = b then u + 2 * e else u' + e

/-- Qualification against all bins. Nothing about widths or sectors. -/
def Crossable (B : Bourse x y H K) (p : Duo x y v) (h : ℚ)
    (z : x.P.Yaw) (w : y.P.Yaw) (d : Bool) : Prop :=
  ∀ a : Bracket x y, a.left.yaw = 0 → a.right.yaw = 0 →
    (∀ i, (strike a z w i).Open p h) → ∀ k, Crossbar B a h z w d k

lemma route
    (ok : B.Valid p P C)
    (pos : 0 < h)
    {z : x.P.Yaw} {w : y.P.Yaw} {d}
    (cross : Crossable B p h z w (!d))
    {t : Qty} {A : Batch M.N}
    (base : ((ground x y t).bracket A).Open p h)
    (down : ∀ i, Down B p P h (turnSeat z w i t) t A) :
    streak B h (turnSeat z w d t) t A ≤ streak B h (turnSeat z w (!d) t) t A :=
  coverage (z := z) (w := w) ok ⟨h,pos,le_rfl⟩ base down d
    (cross _ rfl rfl (fun i => (down i).1))

lemma crossing
    (ok : B.Valid p P C)
    (pos : 0 < h)
    {L : YawPair x y} {d : Bool} {t : Qty} {u u' e : ℚ}
    (cross : Crossable B p h
      (L.ray false (bumps d u u' e false)) (L.ray true (bumps d u u' e true)) (!d))
    {earn earn'}
    (one : Stop B p P h e d (L.ray d) t u earn)
    (two : Stop B p P h e (!d) (L.ray (!d)) t u' earn') :
    Crossing B v.wharf.st h L (fun _ => e) d t u u' := by
  intro A m E c slot
  have p₁ : Sleeve.Room e u (u+2*e) := ⟨by linarith [one.nn,one.reserve],le_rfl⟩
  have p₂ : Sleeve.Room e u' (u'+e) :=
    ⟨add_nonneg two.nn two.reserve.le, by linarith [two.reserve]⟩
  obtain ⟨base,s₁⟩ := down_ray one slot p₁
  have s₂ := (down_ray two slot p₂).2
  have k := route ok pos cross base
  simp only [turn_ray L (bumps d u u' e)] at k
  have down : ∀ i, Down B p P h (L.seat i t (bumps d u u' e i)) t (.word A E) := by
    intro i
    cases d <;> cases i
    · exact s₁
    · exact s₂
    · exact s₂
    · exact s₁
  cases d <;> exact k down

end

/-!
## Flash in the transfer direction

Direction convention: at a passage from `b` to `!b`,
the `b` poses should cost more. Passage slides labels
from `!b` to `b`. The flash transfer direction therefore labels
the `!b` side.
-/

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

variable {H : Head P}
  {I : Type} {M : Machine I}


open Sleeve Gold
variable {q : Policy H} {e : Book H} {Ω : Worth.Mask S}

lemma Book.Posted.flash [HaveLocale] {W} (s : e.Posted q W)
    {b u u'} (nn : 0 ≤ u) (nn' : 0 ≤ u')
    (hp : q.passage b u u' Ω) :
    Flash P.s q.j
      (tune H false _ (e.ray false (bumps b u u' e.d false)))
      (tune H true _ (e.ray true (bumps b u u' e.d true)))
      (!b) Ω := by
  obtain ⟨θ,pos,gap,link⟩ := s.transfer hp
  refine ⟨e.unit q, fun i => bumps b u u' e.d i, θ,
    fun i => ⟨_,s.unit_bounds i⟩, ?_,
    fun x => s.read false _ (x,x), fun x => s.read true _ (x,x), pos, ?_, ?_⟩
  · intro i
    apply Rat.cast_nonneg.mpr
    unfold bumps
    split <;> linarith [s.run]
  · apply gap.trans
    apply mul_le_mul_of_nonneg_right _ pos.le
    rw [← Rat.cast_sub, ← Rat.cast_sub, Rat.cast_le]
    cases b <;> simp [bumps] <;> linarith [s.run]
  · intro t ht f hf x y
    cases b
    · exact link ht (y,x) f hf
    · exact link ht (x,y) f hf

variable [Serre.Available.{0}]

/-- Routing inputs at a stage. It is enough to flash for all the
mask, via Gold. These can therefore be supplied independently
of the policy. -/
def Tracks (r : Cab M P) (a : Staff M) (j : Jubilee P) : Prop :=
  let p := press r a j
  (∃ C, p.B.Valid p.duo p.crest C) ∧
  (∀ {h : ℚ}, 0 < h →
    ∀ (z : (j.H.counter false j.X).Yaw) (w : (j.H.counter true j.Y).Yaw) (d : Bool),
      Flash P.s h (tune j.H false j.X z) (tune j.H true j.Y w) d j.Ω →
      Crossable p.B p.duo h z w d)

lemma Book.Posted.crossed [HaveLocale] {W} (s : e.Posted q W)
    {o : Round e.spindle Ω} {r : Cab M P} {a : Staff M}
    (tr : Tracks r a o.j) :
    Crossed q o r a := by
  obtain ⟨⟨C,val⟩,run⟩ := tr
  intro b u u' hp x stop stop' A m E c slot
  have pos := s.shelf.pos
  have fl := s.flash stop.nn stop'.nn hp
  exact crossing (L := o.yaw r a) val pos (run pos _ _ _ fl) stop stop'
    (slot.repad (p := 2) (by norm_num) r.wheel.starts)

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist

module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Actual
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Sides
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc

/-!
# Exchange tolls

Open collisions admit a finite exchange toll, stable in a tag neighborhood.
Quakes with such tolls are Complete: every site on either side belongs to
a unique pair. And across two tagged quakes of the same shape, through
depth d+c on one side implies through d on the other (if tags agree through
d+c, toll c for the first quake). Proofs use Exchange.actualKit.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Exchange

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
variable {c d : ℝ}

lemma Toll.isOpen (h : q.Toll c) : q.Open := by
  rcases h.2 with o | ⟨i,j,e,_,hsep,_⟩
  · exact .inl o
  · exact .inr ⟨i,j,e,hsep.not_assoc⟩

lemma Open.toll (h : q.Open) : ∃ c, q.Toll c := by
  rcases h with o | ⟨i,j,e,h⟩
  · exact ⟨0, le_rfl, .inl o⟩
  · obtain ⟨r,hr⟩ := exists_separates h
    exact ⟨max 0 _, le_max_left .., .inr ⟨i,j,e,r,hr,le_max_right ..⟩⟩

lemma open_iff_toll : q.Open ↔ ∃ c, q.Toll c :=
  ⟨Open.toll, fun ⟨_,h⟩ => h.isOpen⟩

private abbrev sides (l : S.Scope p) (a : S.QuakeShape) : Sides S.n S.Emb S.Leg :=
  ⟨S.aux, a.order, a.step, a.rank_one,
    a.nodup, a.mem, l.perm⟩

private lemma paid_iff : q.Toll c ↔ (sides l q.shape).Paid q.tag false true c := Iff.rfl

private lemma paid (h : q.Toll c) (s t : Bool) : (sides l q.shape).Paid q.tag s t c :=
  (paid_iff.mp h).sides s t

private lemma matchPair (x : q.Pair) (s t : Bool) :
    Sides.Matches (S := sides l q.shape) (f := q.tag) (s := s) (t := t) (x.string s) (x.string t) := by
  cases s <;> cases t
  · exact .refl _
  · exact x.compat
  · exact .symm x.compat
  · exact .refl _

lemma Toll.perturb (h : q.Toll c) {q' : l.Quake} (e : q.shape = q'.shape) (hlt : c < d)
    (ht : TagSynch d q.tag q'.tag) : q'.Toll c := by
  apply paid_iff.mpr
  rw [← e]
  exact (paid h false true).perturb hlt ht

lemma Open.local_toll (h : q.Open) :
    ∃ c d, 0 ≤ c ∧ c < d ∧ ∀ q' : l.Quake, q.shape = q'.shape →
      TagSynch d q.tag q'.tag → q'.Toll c := by
  obtain ⟨c,hc⟩ := h.toll
  obtain ⟨d,hd⟩ := exists_gt c
  exact ⟨c, d, hc.1, hd, fun _ e => hc.perturb e hd⟩

private lemma inj (h : q.Toll c) (s : Bool) {x y : q.Pair} (e : x.site s = y.site s) :
    x = y := by
  have he : x.string s = y.string s := congrArg Site.string e
  refine Pair.ext ?_ (show x.label = y.label from congrArg Site.label e)
  funext t
  have m := matchPair x s t
  rw [he] at m
  exact (paid h s t).unique_match actualKit m (matchPair y s t)

private def pair (x : q.String false) (y : q.String true) (h : q.Compat x y)
    (a : MGL.AutoSpace S.n F) : q.Pair :=
  ⟨Bool.rec x y, a, h⟩

theorem Toll.complete (h : q.Toll c) : q.Complete := by
  intro s
  refine ⟨fun _ _ => inj h s, ?_⟩
  cases s
  · rintro ⟨x,a⟩
    obtain ⟨y, m⟩ := (paid h false true).exists_match actualKit x
    exact ⟨pair x y m a, rfl⟩
  · rintro ⟨y,a⟩
    obtain ⟨x, m⟩ := (paid h true false).exists_match actualKit y
    exact ⟨pair x y m.symm a, rfl⟩

lemma Open.complete (h : q.Open) : q.Complete :=
  let ⟨_,h⟩ := h.toll
  h.complete

private lemma transfer {n p : ℕ} [Fact p.Prime] {E I K : Type}
    [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
    {a : Sides n E I} {f g : a.Panel → Tag p K} {s t}
    (h : a.Paid f s t c) (ht : TagSynch (d + c) f g)
    {x : a.Rope f s} {x' : a.Rope g s} {y : a.Rope f t} {y' : a.Rope g t}
    (m : Sides.Matches x y) (m' : Sides.Matches x' y')
    (hx : Tags.String.Synch (d + c) x x') :
    Tags.String.Synch d y y' := by
  have tr := h.transfer actualKit (d := d) ht m m' ⟨hx.lat, hx.aux⟩
  exact ⟨tr.lat, tr.aux⟩

theorem Toll.synch (h : q.Toll c) {g : S.clock.Panel → StringTag p}
    (ht : TagSynch (d + c) q.tag g)
    (x : q.Pair) (y : ({ q with tag := g } : l.Quake).Pair) (s t : Bool)
    (hx : Tags.String.Synch (d + c) (x.string s) (y.string s)) :
    Tags.String.Synch d (x.string t) (y.string t) := by
  exact transfer (paid h s t) ht (matchPair x s t) (matchPair y s t) hx

lemma Toll.synch_same (h : q.Toll c) (x y : q.Pair) (s t : Bool)
    (hx : Tags.String.Synch (d + c) (x.string s) (y.string s)) :
    Tags.String.Synch d (x.string t) (y.string t) :=
  h.synch (.refl _) x y s t hx

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

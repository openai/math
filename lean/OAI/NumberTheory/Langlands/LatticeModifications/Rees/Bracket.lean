module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Scoreboard
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease

/-!
# Eligibility bracket for joint-aperture Rees specialization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}

abbrev Window (h : ℚ) := Set.Ioc (0 : ℚ) h

def Margin (x : Pod S B) (r : ℚ) (e : Entry I x.P.Yaw) :=
  x.edict.head.live (e.width - r • x.F.extend x.H) e.yaw

structure Bracket (x y : Pod S B) where
  left : Entry I x.P.Yaw
  right : Entry I y.P.Yaw
  box : Batch B.N

namespace Bracket

variable (p : Duo x y v)

structure Open (h : ℚ) (a : Bracket x y) : Prop where
  swarm : Swarm v.wharf.st (a.left.width + a.right.width) a.box
  badge : ∃ m, Badge v.wharf.st a.box m
  closed : Swarm {v.wharf.st with pad := 0} (a.left.width + a.right.width) a.box
  single : a.left.yaw = 0 ∨ a.right.yaw = 0
  left : Margin x ((p.C + 1) * h) a.left
  right : Margin y ((p.C + 1) * h) a.right

def angle (v : Arena S B) (j : ℚ) : v.Yaw :=
  v.m.climb (.const _ j)

def tag (a : Bracket x y) (j : ℚ) : Entry (v.turret.Year I) v.Yaw :=
  Entry.pure (angle v j) + (v.legacy p.left).entry a.left + (v.legacy p.right).entry a.right

def upper (a : Bracket x y) (j : ℚ) :
    Sheet (v.turret.machine B).N v.Yaw :=
  ⟨v.turret.parcel B a.box, tag p a j⟩


lemma width_tag (a : Bracket x y) (j : ℚ) :
    (tag p a j).width = a.left.width + a.right.width :=
  congrArg (· + _) (zero_add _)

variable {p} {h : ℚ} {a : Bracket x y}

lemma Open.live (fits : p.Fits) (g : Open p h a) (j : Window h) :
    v.head.Live (tag p a j) := by
  unfold PIT.Heading.Live
  rw [width_tag]
  refine fits.saddle.live (a := Sway.const v.U j) ?_ (fits.saddle.reserve ?_ ?_) g.left g.right
  · simpa using j.prop.1
  · simpa using j.prop.1
  · simpa using j.prop.2

private lemma use_parcel (t : Turret) (q : Batch B.N) :
    (t.parcel B q).use = q.use ∘ Prod.snd := rfl

theorem swarm_up {s : Station I} {w q}
    (g : Swarm (M := B) s w q) (t : Turret) (pad : (t.station s).pad = s.pad) :
    Swarm (t.station s) w (t.parcel B q) where
  width := by
    obtain ⟨z, n, hz⟩ := g.width
    have k := t.snd s.U
    exact ⟨z ∘ Prod.snd, ⟨n.supports, k.eventually n.current, k.eventually n.le,
      fun c ε h => by rw [pad]; exact k.eventually (n.upper c ε h)⟩, k.eventually hz⟩
  allowed := by rw [use_parcel]; exact Turret.allowed_up g.allowed
  spare := by rw [use_parcel]; exact Turret.buffered_up g.spare
  white := g.white
  markers := by
    obtain ⟨c, h⟩ := g.markers
    exact ⟨c, (t.snd _).eventually h⟩

theorem Open.valuable (fits : p.Fits)
    (g : Open p h a) (j : Window h) :
    Valuable (v.turret.station v.wharf.st) v.head (upper p a j) where
  swarm := by
    unfold upper
    dsimp only
    rw [width_tag]
    exact swarm_up g.closed _ rfl
  live := g.live fits _


/-- Reuse the unmasked Wheel arrow on every mask of the Peak reader. -/
def amplify (v : Arena S B) {a b} (f : Tape B a b) :
    MX (v.turret.machine B) (v.turret.parcel B a) (v.turret.parcel B b) :=
  fun i _ => f i.2

abbrev Log (p : Duo x y v) (h : ℚ) :=
  {a : Bracket x y // Open p h a}

end Bracket

open scoped Ac

abbrev Lots (a b : Bracket x y) := Tape B a.box b.box

abbrev High (v : Arena S B) :=
  Passage (v.turret.machine B) v.Yaw

abbrev Crown (v : Arena S B) :=
  Reader (v.turret.machine B) v.Yaw

/-- Annual Rees data at an era station. Total; only queried on
Bracket.Open and earned arrows. The base track is often called V. -/
structure Bourse (x y : Pod S B) (H : Heart) (K : Type) where
  base : Track (Lots (x := x) (y := y)) H.C
  pays (a b : Bracket x y) : Lots a b → Prop
  delta : ℚ → Track (Lots (x := x) (y := y)) H.C
  beta (j : ℚ) (k : K) (a) : Mor (base.obj a) ((delta j).obj a)

namespace Bourse
variable {H : Heart} {K : Type}
variable (b : Bourse x y H K) (p : Duo x y v)
  (P : High v) (R : Crown v)
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-- Full earnings test. -/
structure Earns (h : ℚ) (a d : Bracket x y) (f : Lots a d) : Prop where
  base : b.pays a d f
  upper (j : Window h) :
    P.pass false (upper p a j) (upper p d j) (amplify v f)

abbrev Edge (h : ℚ) (a d : Log p h) :=
  {f // b.Earns p P h a d f}

@[instance_reducible]
def fiber (h : ℚ) (j : Window h) : Track (b.Edge p P h) H.C where
  obj a := (b.delta j).obj a
  map e := (b.delta j).map e.val

@[instance_reducible]
def limit (h : ℚ) (j : Window h) : Track (b.Edge p P h) R.heart.C where
  obj a := R.obj (upper p a j)
  map e := R.map _ _ (amplify v e.val)

variable [Serre.Available.{0}]

/-- The comparison with the aggregate reader over all windows of apertures. -/
structure Valid : Prop where
  natural {h : ℚ} (j : Window h) (k : K) {a d} (e : b.Edge p P h a d) :
    b.base.map e.val ≫ₐ b.beta j k d = b.beta j k a ≫ₐ (b.delta j).map e.val
  joint {h : ℚ} (j : Window h) (a : Log p h) {Z} {u v : Mor ((b.delta j).obj a) Z} :
    (∀ k, b.beta j k a ≫ₐ u = b.beta j k a ≫ₐ v) → u = v
  bridges :
    ∃ (T₀ T : Type) (V : UFrame T₀) (U : UFrame T)
      (F : AF R.heart.C (stage U (stage V H.C))),
      V.CI ∧ U.CI ∧ F.Exact ∧
      (∀ X, len _ (F X) = len _ X) ∧
      ∀ h, Carries V U (b.fiber p P h) (fun j => (b.limit p P R h j).post F)

end Bourse

end OAI.NumberTheory.Langlands.LatticeModifications.Rees

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Still
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rent

/-!
# Licensure at every pin for mature mintage deliveries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Sleeve Supply

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Once redemptions can be promoted to licenses via Still, we have
bounty not just existentially but uniformly at all flights paid by the
baton (of specified length, Valid and Bright as here). This makes it
possible to use bounty on rows **at the restriction of the flat flight**.
-/
def Ripe (s t : Station I) (v : Viewer M) (r : Recipe s.U v.lamp Z)
    (wide : Qty → Prop) (n : ℕ) :=
  ∀ y, t.F.Sunray y →
    ∃ b : Baton M, b.Stock t y ∧
      ∀ φ : Flight M n, φ.Valid s y → φ.Bright s → b.Paid t y φ.f →
        φ.Runs t (bareOffice t.F v) (bareHead t.F) y 0 ∧
          ∀ m, (r.wage wide).License s v y 0 φ m

variable {s t : Station I} {v : Viewer M} {n : ℕ}

private lemma honor
    {w : Wage s.U v.lamp Z} [s.U.CI]
    (adj : s.Adjusted) (still : Still s v) (seats : Wage.Seats s w) (even : Wage.Even s w)
    {y g} (stride : w.Stride y g)
    {φ : Flight M n} (val : φ.Valid s y) (first : φ.First s)
    (st : ∀ j, ∀ᶠ i in s.U.f, (φ.Y j i).Steps)
    (rd : Redeems s w y g φ.f) (m) :
    w.License s v y g φ m := by
  intro x d pose c a place
  obtain ⟨_,sw⟩ := place.1
  rcases (Wage.nonneg_cost sw).eq_or_lt with rfl|pos
  · exact seats.works_zero still.floats val stride pose place
  refine seats.license even still val stride ?_ x d pose c a place
  refine seats.test still.floats booking_real ((sw.placeable pos).reserves v adj)
    stride val first st ?_
  exact fun pose pos grid =>
    rd _ _ (fun _ => stride.repeat_pose pose _) pos (grid_iff_pack.mp grid)

variable {r : Recipe s.U v.lamp Z} {wide : Qty → Prop}

lemma ripe_of [s.U.CI]
    (adj : s.Adjusted) (still : Still s v)
    (seats : Wage.Seats s (r.wage wide)) (even : Wage.Even s (r.wage wide))
    (e : AddRoom t s)
    (up : ∀ y, t.F.Sunray y → (r.wage wide).Stride y 0)
    (mint : BareMint s t v r wide n) : Ripe s t v r wide n := by
  intro y sun
  obtain ⟨b,stock,use⟩ := mint y sun
  refine ⟨b,stock,fun φ val bright paid => ?_⟩
  obtain ⟨run,rd⟩ := use paid
  exact ⟨run,honor adj still seats even (up y sun) val bright.1
    (by rw [←e.eqU]; exact paid.steps) rd⟩

lemma Ripe.bountiful (h : Ripe s t v r wide n)
    (e : AddRoom t s) (full : WellStocked t.U t.K t.F) :
    r.Bountiful s v wide t := by
  rintro y _ ⟨sun,rfl⟩ d many A spare
  obtain ⟨b,stock,use⟩ := h y sun
  obtain ⟨φ,u,val,bright,free,paid⟩ :=
    e.flight stock full sun.supports sun.nonneg n many spare
  obtain ⟨run,lic⟩ := use φ val bright paid
  exact ⟨_,φ,⟨u,run.endorsed u⟩,free,bright,lic⟩

open Filter
variable {J : Type} {W : UFrame J} {N : J → Type} (u : Woof I W N)

@[instance_reducible]
def leg (φ : Flight M n) (j) : Flight (u.machine M j) n where
  q i :=
    let q := φ.q (u.toYear j i)
    ⟨q.ped,q.gain,q.act⟩
  Y := u.words φ.Y j
  f := u.steps φ.f j

@[instance_reducible]
def viewer (v : Viewer M) (j) : Viewer (u.machine M j) where
  lamp := u.lamp v.lamp j
  mask _ := v.mask _

variable {u} {φ : Flight M n} {y : Qty}

omit [Serre.Available] in
lemma valid_leg (h : u.Holds s.U) (a : φ.Valid s y) :
    ∀ᶠ j in W.f, (leg u φ j).Valid (u.station s j) y := by
  obtain ⟨r,single⟩ := a.single
  filter_upwards [h.iff.mp a.sound, h.iff.mp a.performs,
    h.setup (.of_forall fun _ => rfl) a.setup,
    h.iff.mp a.plain, h.iff.mp a.gain, h.iff.mp single] with j a b c d f g
  refine ⟨a.mono fun _ t => ⟨t.rank,t.bot,t.id,t.seq⟩,b,c,d,f,u.read r j,g⟩

omit [Serre.Available] in
lemma bright_leg (h : u.Holds s.U) (a : φ.Bright s) :
    ∀ᶠ j in W.f, (leg u φ j).Bright (u.station s j) := by
  filter_upwards [h.iff.mp a.1, h.iff.mp a.2.1, h.iff.mp a.2.2] with _ a b c
  exact ⟨a,b,c⟩

/-- Base has renewal, rows have mature mintage.
Each supplies a policy for licensing. Match flights. -/
lemma charter
    (hu : u.Holds s.U) (ord : InOrder u)
    (e : AddRoom t s) (full : WellStocked t.U t.K t.F)
    (adj : t.Adjusted)
    (rates : (bareOffice t.F v).duo.Rates t (bareHead t.F))
    (peer : (bareOffice t.F v).duo.Peer t (bareHead t.F))
    (ren : r.Lasts s v wide (dry t v))
    {r' : ∀ j, Recipe (u.inner j) (viewer u v j).lamp Z}
    (rows : ∀ᶠ j in W.f, Ripe (u.station s j) (u.station t j)
      (viewer u v j) (r' j) wide n)
    (sun : t.F.Sunray y)
    {d : Roles I} (many : ManyRoles s.U d)
    {A} (spare : RoleSpare s.U A) :
    ∃ φ : Flight M n,
      φ.Valid s y ∧ (∀ m, (r.wage wide).License s v y 0 φ m) ∧
      φ.Bright s ∧ φ.Free s.U d A ∧
      ∀ᶠ j in W.f, (leg u φ j).Valid (u.station s j) y ∧
        ∀ m, ((r' j).wage wide).License (u.station s j) (viewer u v j)
          y 0 (leg u φ j) m := by
  have (j : J) : Nonempty (Baton (u.machine M j)) := ⟨fun _ _ _ => True⟩
  obtain ⟨b,g⟩ := W.eventually_exists.mp (rows.mono fun j row => row y sun)
  obtain ⟨bat,sash⟩ := Sash.exists_of ord b
  have ht : u.Holds t.U := e.eqU.symm ▸ hu
  obtain ⟨φ,a,val,bright,free,paid⟩ := e.flight
    (sash.stock ht (g.mono fun _ r => r.1)) full sun.supports sun.nonneg n many spare
  have vr := valid_leg hu val
  have br := bright_leg hu bright
  have run : φ.Runs t (bareOffice t.F v) (bareHead t.F) y 0 := by
    have quiet : Quiet t φ.Y := fun k => (paid.steps k).mono fun _ hl => hl.plain
    refine relay ht adj rates peer sash paid quiet ?_
    filter_upwards [g,vr,br] with j s val b paid _
    have eq : u.duplex (bareOffice t.F v).duo j =
        (bareOffice t.F (viewer u v j)).duo := by
      unfold bareOffice Woof.duplex
      congr 1
      funext _ c
      cases c <;> rfl
    rw [eq]
    exact (s.2 _ val b paid).1
  refine ⟨φ,val,fun m => ren m _ _ _ φ ⟨⟨sun,rfl⟩,a,run.endorsed a⟩,bright,free,?_⟩
  filter_upwards [g,vr,br,sash.paid ht paid] with j s v b paid
  exact ⟨v,(s.2 _ v b paid).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

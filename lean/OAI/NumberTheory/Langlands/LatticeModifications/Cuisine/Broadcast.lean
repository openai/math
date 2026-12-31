module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo.Rebound
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight.Valid.Arm
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh

@[expose] public section

/-!
# Broadcast

Early seeds suffice to read. At a final stamp, seeds alone suffice.
One may reroll the roles and continue reading.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {s : Station I} {e : Edict M D ι} {o : Office M D}
  {w : Wage s.U o.lamp Z}
variable {r : Route M} {yaw : ℚ → D} {ray : Qty → ℚ → Prop}
variable {j : Ambo M D}

lemma Drive.rerolled (h : Drive s e o w r yaw)
    {R} (k : Enough e.st.U R) :
    Drive s (rerole e R) o w r yaw :=
  { h with guardian := h.guardian.rerolled k }

omit [GeneralizedBooleanAlgebra Z] in
lemma Ambo.Tower.rerolled (b : j.Tower s e o w r yaw ray) (R) :
    j.Tower s (rerole e R) o w r yaw ray :=
  { b with }

namespace Drive

variable (h : Drive s e o w r yaw) (b : j.Tower s e o w r yaw ray)
include h b

lemma airs : j.Airs s e o w :=
  ⟨b.plays,h.guardian,b.sends h.guardian,h.seats,h.even⟩

lemma clears {u g} (p : r.pitch u g) :
    j.Clears e w u (yaw g) := by
  intro c z k
  induction k with
  | zero => simpa

  | succ k ih =>
    rw [succ_nsmul,← add_assoc]
    refine ⟨h.advance p ih.1,?_⟩
    rw [Entry.width_add,j.watch.width_add, Entry.yaw_add]
    change w.pose _ (j.pay (_ + yaw g))
    rw [b.step p]
    exact h.stride p ih.2

lemma card {n} {φ : Flight M n} {u g} (p : r.Works u g φ)
    (role : ∀ᶠ i in e.st.U.f, ∀ t ∈ φ.all i, t.addr.role ∈ e.roles i) :
    j.Card s e φ u g (yaw g) :=
  have a := h.axis p
  ⟨a.1, h.valid p, a.1.launch_ok h.guardian.key.guard h.motion a.2 role _, b.step p.1⟩

variable (k : w.EarlySeeds s o.toViewer r ray j.pin e.st j.stamp)
include k

lemma rung (z : Z) {P Q} {u g} (l : ray u g)
    (lift : ∀ c ∈ P, ∀ n : ℕ, 0 < n → c + n • fare I u (yaw g) ∈ Q) :
    Voyage.Step e (j.face e w) j.stamp
      (Voyage.Pivot e (j.face e w) j.stamp (j.read o w z)) P Q := by
  have := h.ci
  intro A sp _ _
  have many := h.guardian.key.basic.roles
  rw [b.plays.agree] at sp many
  obtain ⟨n,φ,p,f,d,e₀⟩ := k u g l _ many _ sp
  rw [← b.plays.agree] at f
  have c := h.card b p f.roles
  refine ⟨φ.launch u (yaw g),c.arm,(h.airs b).pivot c d z,
    ?_,?_,fun _ _ => c.valid.uses _,?_,fun _ _ q _ => h.clears b p.1 _ q _⟩

  · filter_upwards [c.valid.launch_all (yaw g),f.apart] with i e; rw [e]; exact id
  · filter_upwards [c.valid.launch_all (yaw g),e₀] with i e; rw [e]; exact id
  · intro _ m v hv
    apply lift _ m (level v)
    have l0 : level (⊥ : Vtx (φ.launch u (yaw g)).n) = 0 := by simp [level]
    have hb := level_add_codim (⊥ : Vtx (φ.launch u (yaw g)).n)
    have h := level_add_codim v
    by_contra! hc
    exact hv (eq_of_codim bot_le (by omega)).symm

lemma broadcast : j.honest e o w := by
  have := h.ci
  apply (h.airs b).audible
  intro z P fin supp x
  let pr (c : Entry I D) := (c.width,c.yaw)
  obtain ⟨u,g,v,l,a,d,s⟩ := b.tall _ (fin.image pr)
    (by rintro _ ⟨_,m,rfl⟩; exact supp _ m) x
  let Q := {t | ∃ c ∈ P, ∃ n : ℕ, 0 < n ∧ c + n • fare I u (yaw g) = t}
  refine .step (Q := Q) (h.rung b k z a (fun c m n pos => ⟨_,m,_,pos,rfl⟩))
    (.step (h.rung b k z d ?_) (.done le_rfl))
  rintro _ ⟨_,m,_,p,rfl⟩ _ pos
  exact s _ _ ⟨_,m,rfl⟩ _ _ p pos

end Drive


lemma Drive.broadcast_final (h : Drive s e o w r yaw) (b : j.Tower s e o w r yaw ray)
    (k : w.Seeds s o.toViewer r ray j.pin)
    (f : j.stamp.Final e.st) :
    j.honest e o w := by
  apply h.broadcast b
  intro u g l R many A sp
  obtain ⟨_,_,p,z,d⟩ := k _ _ l _ many _ sp
  have m := (h.axis p).1.setup.usage
  exact ⟨_,_,p,z,d,f.2 _ m.toAllowed m.spare⟩


/-!
# Regeneration

An array at this pin. Given seeds there, can cash *any* valid flight of the
route. We may reconfigure roles to fit the flight. Every station can still
broadcast since the seeds are callable at any ample roles. This produces
tests by the return lemma.
-/

omit [Serre.Available] in
lemma Enough.capture {R} (k : Enough s.U R) {n} {φ : Flight M n} {u}
    (v : φ.Valid s u) :
    ∃ R, Enough s.U R ∧ ∀ᶠ i in s.U.f, ∀ t ∈ φ.all i, t.addr.role ∈ R i := by
  obtain ⟨a,m⟩ := v.single
  refine ⟨fun i => insert (a i) (R i),⟨?_,?_⟩,m.mono fun i h t l => Or.inl (h t l)⟩
  · exact k.roles.enlarge (.of_forall fun i => Set.subset_insert ..)
  exact (k.exterior.erase a).enlarge (.of_forall fun _ _ z t =>
    t.elim z.2 z.1)

namespace Drive

variable [KeystoneLaw] [Upper.Theorem] {m : I → Marker}
variable (h : Drive s e o w r yaw)

include h
lemma regen_test
    (f : Arrayed s e o w r yaw ray m) (k : w.Seeds s o.toViewer r ray m)
    {u g n} {φ : Flight M n} (p : r.Works u g φ) :
    w.Test s o.toViewer u g φ m := by

  have := h.ci
  obtain ⟨R,rich,fits⟩ := h.guardian.enough.capture (h.axis p).1
  intro x b pose t pos
  obtain ⟨j,y,d,a,rfl,c,z,l,rfl,rfl⟩ := f x b pose
  have h := h.rerolled rich
  have a := a.rerolled R
  have b := (h.airs a).rebound (h.broadcast_final a k z)
    (h.card a p fits) (h.clears a p.1) z (y := y) (b := d) ⟨l,pose⟩ pos.le
  rwa [c,mul_one] at b

lemma regen
    (f : Arrayed s e o w r yaw ray m) (k : w.Seeds s o.toViewer r ray m) :
    w.Renews s o.toViewer r m :=
  fun _ _ _ _ p => h.license (h.valid p) (h.stride p.1) fun _ =>
    h.regen_test f k p

end Drive

/-!
# Bid to broadcast

With mobility (test can be transported between pins), seeds can be issued
on bids. And after regenerating anywhere we can move it back anywhere.
-/

namespace Wage

variable (s)

def Mobile (v : Viewer M) (w : Wage s.U v.lamp Z) :=
  ∀ {u g n} {φ : Flight M n} {m}, w.Stride u g → φ.Valid s u →
    w.Test s v u g φ m → ∀ k, w.License s v u g φ k

variable {s}
lemma Mobile.seeds {v : Viewer M} {w : Wage s.U v.lamp Z}
    (l : Mobile s v w)
    (h : Ride s v w r)
    (b : w.Bids s v r) (k) :
    w.Seeds s v r r.pitch k := by
  intro u g pg R many A sp
  obtain ⟨_,_,a,f,_,t⟩ := b u g pg R many A sp
  exact ⟨_,_,⟨pg,a⟩,f,l (h.stride pg) (h.valid ⟨pg,a⟩) t _⟩

end Wage

namespace Drive

variable [KeystoneLaw] [Upper.Theorem]

lemma regen_all (h : Drive s e o w r yaw)
    (l : w.Mobile s o.toViewer)
    {m} (f : Arrayed s e o w r yaw ray m)
    (k : w.Seeds s o.toViewer r ray m)
    (i) :
    w.Renews s o.toViewer r i :=
  fun _ _ _ _ p => l (h.stride p.1) (h.valid p) (h.regen_test f k p) _


lemma lasts (h : Drive s e o w r yaw)
    (l : w.Mobile s o.toViewer)
    {m} (f : Arrayed s e o w r yaw r.pitch m)
    (b : w.Bids s o.toViewer r) (i) :
    w.Renews s o.toViewer r i :=
  h.regen_all l f (l.seeds h.toRide b m) i

end Drive

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

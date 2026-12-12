module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit

/-! # Point towers over away levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Nat (Primes)
open Filter

variable {q : Primes} {d : ℕ}

abbrev Away (q : Primes) : Subgroup GLAd := GLAd.Away {q}

/-- The away domain condition. -/
abbrev Reach (m n : DLvl q d) (g : Away q) := Dom m n g.1

namespace Reach

variable {l m n : DLvl q d} {g h : Away q}

lemma one (p : m ≤ n) : Reach m n 1 := Dom.one p

lemma mul (p : Reach m n g) (p' : Reach l m h) : Reach l n (g*h) := Dom.mul p p'

lemma eventually (m : DLvl q d) (g : Away q) :
    ∀ᶠ n in atTop, Reach m n g := by
  apply m.eventually_dom
  rw [(R.mem_away ..).mp g.2 q (by simp)]
  exact (GLq.K q).one_mem

end Reach

/-- Away system of points. `move` is right action on points. -/
structure Frames (q : Primes) (d : ℕ) where
  X : DLvl q d → Type*
  move {m n} {g : Away q} (r : Reach m n g) : X n → X m
  move_K {m} {g : Away q} (r : Reach m m g) (h : g.1 ∈ K m) (x) : move r x = x
  move_mul {l m n} {g h : Away q} (r : Reach m n g) (s : Reach l m h) (x) :
    move (r.mul s) x = move s (move r x)

namespace Frames

variable (F : Frames q d)
variable {l m n : DLvl q d} {g h : Away q}

abbrev forget (p : m ≤ n) : F.X n → F.X m := F.move (.one p)

lemma compose (r : Reach m n g) (s : Reach l m h) (x : F.X n)
    {a : Away q} (t : Reach l n a) (e : g*h = a) :
    F.move s (F.move r x) = F.move t x := by
  subst a; exact (F.move_mul r s x).symm

lemma forget_forget (p : l ≤ m) (s : m ≤ n) (x : F.X n) :
    F.forget p (F.forget s x) = F.forget (p.trans s) x :=
  F.compose _ _ _ _ (one_mul _)

lemma forget_self (x : F.X m) : F.forget le_rfl x = x :=
  F.move_K _ ((K m).one_mem) x

/-- Infinite frames. -/
@[ext] structure Pt where
  val (m : DLvl q d) : F.X m
  compat {m n : DLvl q d} (p : m ≤ n) : F.forget p (val n) = val m

namespace Pt
variable {F} (x y : F.Pt)

instance : CoeFun F.Pt (fun _ => ∀ m, F.X m) := ⟨val⟩

private lemma move_eq (r : Reach l m g) (s : Reach l n g) :
    F.move r (x m) = F.move s (x n) := by
  rw [← x.compat (le_sup_left (b := n)), ← x.compat (le_sup_right (a := m) (b := n))]
  exact (F.compose _ r _ (show Reach l (m ⊔ n) g from r.mono_right le_sup_left)
    (one_mul _)).trans (F.compose _ s _ _ (one_mul _)).symm

private lemma exists_shift (g : Away q) :
    ∃ z : F.Pt, ∀ {m n} (r : Reach m n g), F.move r (x n) = z m := by
  choose a ha using (fun m : DLvl q d => (Reach.eventually m g).exists)
  refine ⟨⟨fun m => F.move (ha m) (x (a m)), ?_⟩, fun r => x.move_eq _ _⟩
  intro m n p
  have r : Reach m (a n) g := (ha n).mono_left p
  exact (F.compose _ _ _ r (mul_one _)).trans (x.move_eq r (ha m))

@[no_expose] def shift (g : Away q) : F.Pt := (x.exists_shift g).choose

lemma move (r : Reach m n g) : F.move r (x n) = x.shift g m :=
  (x.exists_shift g).choose_spec r

@[simp] lemma shift_one : x.shift 1 = x := by
  ext m
  exact (x.move (.one le_rfl)).symm.trans (F.forget_self _)

lemma shift_mul (g h : Away q) : x.shift (g*h) = (x.shift g).shift h := by
  ext l
  obtain ⟨m,s⟩ := (Reach.eventually l h).exists
  obtain ⟨n,r⟩ := (Reach.eventually m g).exists
  rw [← x.move (r.mul s), F.move_mul r s, x.move, (x.shift g).move]

lemma shift_K (hk : g.1 ∈ K m) : x.shift g m = x m := by
  have r : Reach m m g := Dom.k _ (K_le _ hk)
  exact (x.move r).symm.trans (F.move_K _ hk _)

instance : MulAction (Away q) F.Pt where
  smul g x := shift x g⁻¹
  one_smul y := by change y.shift 1⁻¹ = _; rw [inv_one, shift_one]
  mul_smul g h y := by change y.shift (g*h)⁻¹ = (y.shift h⁻¹).shift g⁻¹; rw [mul_inv_rev, shift_mul]

abbrev stab := MulAction.stabilizer (Away q) x

lemma mem_stab : g ∈ x.stab ↔ x.shift g = x := by
  rw [← Subgroup.inv_mem_iff]
  change x.shift g⁻¹⁻¹ = x ↔ _
  rw [inv_inv]

end Pt

abbrev Orbit := MulAction.orbitRel.Quotient (Away q) F.Pt

variable {F}

def orbit (x : F.Pt) : F.Orbit := Quotient.mk _ x

lemma orbit_eq (x y : F.Pt) : orbit x = orbit y ↔ ∃ g, y = x.shift g := by
  rw [eq_comm, orbit, orbit, Quotient.eq]
  change (∃ g, x.shift g⁻¹ = y) ↔ _
  rw [inv_surjective.exists]
  simp only [inv_inv, eq_comm (a := y)]

lemma shift_out (x : F.Pt) : ∃ g, x = (orbit x).out.shift g :=
  (orbit_eq _ x).mp (orbit x).out_eq

lemma orbit_out (i : F.Orbit) : orbit i.out = i := i.out_eq

lemma orbit_shift (x : F.Pt) (g) : orbit (x.shift g) = orbit x :=
  ((orbit_eq _ _).mpr ⟨g,rfl⟩).symm

variable (F)

/-- Coprojectivity on away levels and transitivity of fibers. -/
structure Good : Prop where
  surj (m : DLvl q d) : Function.Surjective (fun x : F.Pt => x m)
  fiber {m : DLvl q d} (x y : F.Pt) : x m = y m → ∃ k : Away q, k.1 ∈ K m ∧ x.shift k = y

namespace Good

variable {F} (G : F.Good)
include G

lemma cover (y : F.X m) : ∃ (i : F.Orbit) (g : Away q), i.out.shift g m = y := by
  obtain ⟨x,rfl⟩ := G.surj m y
  obtain ⟨g,hg⟩ := shift_out x
  exact ⟨_,g,congrArg (fun z : F.Pt => z m) hg.symm⟩

lemma orbit_unique {i j : F.Orbit} (e : i.out.shift g m = j.out.shift h m) : i = j := by
  obtain ⟨k,-,h⟩ := G.fiber _ _ e
  simpa only [orbit_shift, orbit_out] using congrArg orbit h

lemma ambiguity {x : F.Pt} (e : x.shift g m = x.shift h m) :
    ∃ (γ : x.stab) (k : Away q), k.1 ∈ K m ∧ g = γ.1*h*k := by
  obtain ⟨k,hk,p⟩ := G.fiber _ _ e.symm
  have mem : g*(h*k)⁻¹ ∈ x.stab := x.mem_stab.mpr (by
    rw [x.shift_mul, ← p, ← x.shift_mul, ← x.shift_mul, mul_inv_cancel, x.shift_one])
  exact ⟨⟨_,mem⟩,k,hk, (by change _ = g*(h*k)⁻¹*h*k; simp [mul_assoc])⟩

end Good

end Frames

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

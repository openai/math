module
public import OAI.NumberTheory.RankCircuits.XL.DL.Principal

/-!
# Principal deck representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys


variable {p q : Primes}

/-- A level with finitely many distinguished slots, each principal. -/
structure Harp where
  L : Level
  slots : Finset Primes
  principal : ∀ q ∈ slots, L q = pool q 1

namespace Harp
variable (A : Harp)

def openL : Level := fun q => if q ∈ A.slots then ⊤ else A.L q

theorem le_openL : A.L ≤ A.openL := by intro q; unfold openL; split <;> simp

theorem calm_openL (h : Calm p A.L) (d : p ∉ A.slots) : Calm p A.openL := by
  refine ⟨⟨h.good.mono A.le_openL,h.central.mono A.le_openL⟩,fun q => ?_⟩
  rcases eq_or_ne q p with rfl | e
  · simpa [openL,d] using h.neat q
  rw [Level.neat_ne e]
  exact le_top

theorem conjugate {j} (hj : j ∈ A.openL.ka) (q) {k} (hk : k ∈ A.L q) :
    (j q)⁻¹ * k * (j q) ∈ A.L q := by
  by_cases d : q ∈ A.slots
  · rw [A.principal q d] at hk ⊢
    exact (pool_normal q).conj_mem' k hk _
  · have z : j q ∈ A.L q := by
      simpa [openL,d] using (Level.mem_ka ..).mp hj q
    exact mul_mem (mul_mem (inv_mem z) hk) z

def kernel : Subgroup A.openL.ka := A.L.ka.subgroupOf _


def π (q : Primes) : A.openL.ka →* G q where
  toFun j := red q (j.val q)
  map_one' := map_one _
  map_mul' _ _ := map_mul ..

/-- Clear one slot. -/
def hush (q : Primes) : KA →* KA where
  toFun a l := if l = q then 1 else a l
  map_one' := by funext l; split <;> rfl
  map_mul' _ _ := by funext l; by_cases h : l = q <;> simp [h]

theorem hush_here (q) (a) : hush q a q = 1 := ite_eq_left rfl
theorem hush_away {l q} (d : l ≠ q) (a) : hush q a l = a l := ite_eq_right d

theorem hush_mem {L : Level} {a} (h : a ∈ L.ka) (q) : hush q a ∈ L.ka := by
  rw [Level.mem_ka] at *
  intro l
  rcases eq_or_ne l q with rfl | d
  · rw [hush_here]; exact one_mem _
  · rw [hush_away d]; exact h l

theorem factor (q) (a : KA) : hush q a * KA.single q (a q) = a := by
  funext l
  rcases eq_or_ne l q with rfl | d
  · simp [hush_here]
  · simp [hush_away d,d]

theorem hush_comm (q) (a) (g) : Commute (ig (hush q a)) (hereK q g) := by
  apply commute_hereG
  simp only [evG_ig,hush_here,map_one]
  exact Commute.one_left _

def quiet (q : Primes) : A.openL.ka →* A.openL.ka :=
  ((hush q).comp A.openL.ka.subtype).codRestrict _ (fun j => hush_mem j.prop q)


def lift (q : A.slots) (g : G q) : A.openL.ka :=
  ⟨KA.single q (rises g),by rw [Level.single_mem_ka]; simp [openL,q.prop]⟩

theorem quiet_lift (q : A.slots) (g : G q) : A.quiet q (A.lift q g) = 1 := by
  apply Subtype.ext
  change hush q (KA.single q (rises g)) = (1 : KA)
  funext l
  rcases eq_or_ne l q.val with rfl | d
  · exact hush_here ..
  · simp [hush_away d,d]

theorem π_lift (q : A.slots) (g : G q) : A.π q (A.lift q g) = g := by
  change red q (KA.single q (rises g) q) = g
  simp

theorem π_lift_ne {q l : A.slots} (d : q ≠ l) (g : G l) :
    A.π q (A.lift l g) = 1 := by
  change red q (KA.single l (rises g) q) = 1
  simp [show q.val ≠ l.val by exact fun e => d (Subtype.ext e)]

variable (R X : Type) [CommRing R] [AddCommGroup X] [Module R X]
    [DistribMulAction GA X] [SMulCommClass GA R X]

abbrev space := fixedSpace R X A.L

theorem stage (q : A.slots) : Principal q (A.space R X) :=
  .quarter (A.principal _ q.prop)


/-- The deck action. -/
def deck : Representation R A.openL.ka (A.space R X) where
  toFun j := (DistribSMul.toLinearMap R X (ig j.val)).restrict
    (fun _ h => Fixed.shift_ig h _ (fun q _ hk => A.conjugate j.prop q hk))
  map_one' := by
    ext x
    change ig 1 • x.val = x.val
    rw [map_one,one_smul]
  map_mul' i j := by
    ext x
    change ig (i.val * j.val) • x.val = ig i.val • ig j.val • x.val
    rw [map_mul,mul_smul]

theorem val_deck (j x) :
    (A.deck R X j x).val = ig j.val • x.val := rfl

theorem deck_lift (q : A.slots) (g : G q) :
    A.deck R X (A.lift q g) = (A.stage R X q).rep g := by
  ext x
  rw [val_deck,lift,Principal.val_rep,loud]
  simp

section Slot
variable [AdSmooth X]

theorem deck_kernel (j) (h : j ∈ A.kernel) : A.deck R X j = 1 := by
  ext x
  exact Fixed.eq_ig x.prop h

def port (q : A.slots) : Slot A.kernel (A.deck R X) q where
  r := (A.stage R X q).rep
  π := A.π q
  rest := (A.deck R X).comp (A.quiet q)
  factor j := by
    ext x
    change ig j.val • x.val = ig (hush q j.val) •
      ((A.stage R X q).rep (red q (j.val q)) x).val
    rw [Principal.at_rep,← mul_smul,← ig_single,← map_mul,factor]
  commute j g := by
    unfold Commute SemiconjBy
    ext x
    change ig (hush q j.val) • hereK q (rises g) • x.val =
      hereK q (rises g) • ig (hush q j.val) • x.val
    rw [← mul_smul,(hush_comm ..).eq,mul_smul]
  central j hj := by
    have k : j.val q ∈ pool q 1 :=
      A.principal _ q.prop ▸ (Level.mem_ka A.L _).mp hj q
    obtain ⟨t,e⟩ := red_pool k
    exact ⟨t,e.symm⟩
  fixed j hj := A.deck_kernel R X (A.quiet q j) (hush_mem (L := A.L) hj q)
  full g := by
    refine ⟨_, A.π_lift q g, ?_⟩
    rw [MonoidHom.comp_apply,quiet_lift,map_one]

end Slot

variable {R}

/-- The level with Whittaker equations. -/
def chordSpace (c : ∀ q : A.slots, G q → R) : Submodule R X :=
  A.space R X ⊓ ⨅ q, tuned X (c q)

variable {X}

theorem chord_le (c : ∀ q : A.slots, G q → R) :
    A.chordSpace X c ≤ A.space R X := inf_le_left

theorem mem_chord {c : ∀ q : A.slots, G q → R} {x : X} :
    x ∈ A.chordSpace X c ↔ x ∈ A.space R X ∧ ∀ q, x ∈ tuned X (c q) := by
  rw [chordSpace,Submodule.mem_inf,Submodule.mem_iInf]

theorem mem_chord_iff {c : ∀ q : A.slots, G q → R} {x : A.space R X} :
    x.val ∈ A.chordSpace X c ↔
      ∀ q, x ∈ choir (A.stage R X q).rep (c q) := by
  rw [mem_chord,and_iff_right x.prop]
  exact forall_congr' fun q => (A.stage R X q).tuned_iff x

theorem chord_map {c : ∀ q : A.slots, G q → R} (f : End R X)
    (e : ∀ (g : GA) x, f (g • x) = g • f x)
    {x : X} (hx : x ∈ A.chordSpace X c) :
    f x ∈ A.chordSpace X c := by
  rw [mem_chord] at hx ⊢
  exact ⟨Fixed.map hx.1 f e,fun q => tuned_map f e (hx.2 q)⟩


variable (R X)

/-- No slot-flat vectors on the level. -/
def Pure : Prop := ∀ (q : A.slots) (x : A.space R X),
  Flat (A.stage R X q).rep x → x = 0

variable {R X}

theorem pure_of (h : ∀ (q : A.slots) (x : X), Fixed (A.L.set q (evenPool q)) x → x = 0) :
    A.Pure R X := fun q x f => Subtype.ext (h q _ (Fixed.set x.prop
      (((A.stage R X q).flat x).mp f)))

theorem chord_divides [AdSmooth X]
    (pure' : A.Pure R X) (split : SplitDeck A.kernel (A.deck R X))
    (unit : ∀ q : A.slots, IsUnit (q.val.val : R))
    {c : ∀ q : A.slots, G q → R} (e : ∀ q, Echo (c q))
    (p : R) (divides : ∀ x ∈ A.space R X, ∃ y ∈ A.space R X, p • y = x)
    (x) (hx : x ∈ A.chordSpace X c) :
    ∃ y ∈ A.chordSpace X c, p • y = x := by
  obtain ⟨f,hf,r⟩ := joint_projection (A.port R X) split
    (fun q l d g => ⟨A.lift l g,A.π_lift_ne d g,A.deck_lift R X l g⟩)
    unit pure' e
  obtain ⟨y,hy,rfl⟩ := divides x (A.chord_le c hx)
  let z : A.space R X := ⟨y,hy⟩
  have k := r (p • z) (A.mem_chord_iff.mp hx)
  rw [map_smul] at k
  exact ⟨(f z).val,A.mem_chord_iff.mpr (hf z),congrArg Subtype.val k⟩

end Harp
end OAI.NumberTheory.RankCircuits.XL.DL

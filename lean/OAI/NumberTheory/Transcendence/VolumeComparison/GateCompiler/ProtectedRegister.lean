module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireProducts

/-!
# Protected main register

For *Arithmetic estimates* §H9a (simultaneous inertia rule). A berth marks the
syntax required for the stronger preservation guarantee:
seeds on external registers with no gate primitives, tensored with
the origin on an initial factor and permuted. In this case
scripts on the padded registers can be made to be **permutations**
not touching that factor; and cable layout can set that origin wire
apart. Accordingly main permutations are local for the layout
and commute with the script permutations.

Also here: bookkeeping for the auxiliary registers themselves
(their dimensions divide a power, ensuring preservation of
prime-power dimensions).

Credits as in `Syntax`, `Cable`. See also `PeriodBounds.D.Alphabet` etc
on dimension prime-power bookkeeping.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Equiv

variable {ι : Type}

structure Berth (X : Reg ι) where
  main : Reg ι
  extReg : Reg ι
  join : ∀ i, main i × extReg i ≃ X i

namespace Berth

variable {G : Reg ι → Type*} {X : Reg ι} (B : Berth X)

def seed (x : Seed G B.extReg) : Seed G X :=
  ((Seed.O B.main).tensor x).perm B.join

def SecureOne (x : Seed G X) : Prop :=
  x.gates = [] ∧ ∃ y, x = B.seed y

def Secure (x : Bool → Seed G X) : Prop :=
  ∀ j, B.SecureOne (x j)

def changeMain {i : ι} (p : Perm (B.main i)) : Perm (X i) :=
  (B.join i).permCongr (prodCongr p (.refl _))

def padded (Z : Reg ι) (i : ι) : B.main i × (B.extReg i × Z i) ≃ (X.prod Z) i :=
  (prodAssoc ..).symm.trans (prodCongr (B.join i) (.refl _))

variable (Z : Reg ι)

def liftMain {i : ι} (p : Perm (B.main i)) : Perm ((X.prod Z) i) :=
  prodCongr (B.changeMain p) (.refl _)

def liftExt {i : ι} (q : Perm (B.extReg i × Z i)) : Perm ((X.prod Z) i) :=
  (B.padded Z i).permCongr (prodCongr (.refl _) q)

variable {Z}

def PreservesWires (b : Cable (X.prod Z)) : Prop :=
  ∃ c : Cable (B.extReg.prod Z),
    b = ((Cable.O B.main).tensor c).perm (B.padded Z)

def SecuresScript (s : Script G (X.prod Z)) : Prop :=
  ∃ q : ∀ i, Perm (B.extReg i × Z i), s = Script.perm (fun i => B.liftExt Z (q i))

private def tags : {X : Reg ι} → Seed G X → Option (Reg ι × Reg ι)
  | _, .tensor (X := X) (Y := Y) .. => some (X,Y)
  | _, _ => none

lemma unique {B B' : Berth X} {x : Seed G X}
    (h : B.SecureOne x) (k : B'.SecureOne x) : B = B' := by
  rcases B with ⟨M,E,j⟩
  rcases B' with ⟨M',E',j'⟩
  rcases h.2 with ⟨y,rfl⟩
  rcases k.2 with ⟨z,e⟩
  obtain ⟨a,b,c⟩ := Seed.perm.inj e
  have d : (⟨M.prod E, (Seed.O M).tensor y⟩ : Σ X, Seed G X) =
        ⟨M'.prod E', (Seed.O M').tensor z⟩ := Sigma.ext a c
  have e : some (M,E) = some (M',E') :=
    congrArg (fun v : Σ X, Seed G X => tags v.2) d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have q : j = j' := eq_of_heq b
  rw [q]

variable (Z)

lemma liftMain_padded {i : ι} (p : Perm (B.main i)) (x) :
    B.liftMain Z p (B.padded Z i x) = B.padded Z i (p x.1, x.2) := by
  simp [liftMain, padded, changeMain, permCongr_apply]

lemma liftExt_padded {i : ι} (q : Perm (B.extReg i × Z i)) (x) :
    B.liftExt Z q (B.padded Z i x) = B.padded Z i (x.1, q x.2) := by
  simp [liftExt, permCongr_apply]
  rfl

lemma commute {i : ι} (p : Perm (B.main i)) (q : Perm (B.extReg i × Z i)) :
    Commute (B.liftMain Z p) (B.liftExt Z q) := by
  apply Equiv.ext
  rintro x
  obtain ⟨x, rfl⟩ := (B.padded Z i).surjective x
  rw [Perm.mul_apply, Perm.mul_apply, liftExt_padded, liftMain_padded, liftMain_padded,
    liftExt_padded]

lemma securesScript_ident : B.SecuresScript (Script.ident (G := G) (X.prod Z)) := by
  refine ⟨fun _ => Equiv.refl _, congrArg Script.perm (funext fun i => ?_)⟩
  apply Equiv.ext
  rintro x
  obtain ⟨x, rfl⟩ := (B.padded Z i).surjective x
  rw [liftExt_padded]
  rfl

variable {B Z}

open Tensor in
lemma PreservesWires.local_liftMain {b : Cable (X.prod Z)} (h : B.PreservesWires b)
    (step : ι → ℝ) {i : ι} (p : Perm (B.main i)) :
    (b.layout step i).Local (b.layout step i) (B.liftMain Z p) := by
  obtain ⟨c, rfl⟩ := h
  rw [Cable.layout, Cable.layout, Cable.layout]
  intro t x y
  obtain ⟨x, rfl⟩ := (B.padded Z i).surjective x
  obtain ⟨y, rfl⟩ := (B.padded Z i).surjective y
  rw [liftMain_padded, liftMain_padded, Layout.rel_comap, Layout.rel_comap]
  simp only [symm_apply_apply]
  exact fun h => ⟨(Layout.at_atom 0 p).local_atom t h.1, h.2⟩

end Berth

/-- X is obtained from Y without introducing new primes into dimensions.
We ask also for a uniform exponent through the cloud. -/
def DivPow (X Y : Reg ι) : Prop :=
  ∃ n : ℕ, ∀ i, Fintype.card (X i) ∣ Fintype.card (Y i) ^ n

namespace DivPow

variable {X Y Z : Reg ι}

lemma of_dvd (h : ∀ i, Fintype.card (X i) ∣ Fintype.card (Y i)) :
    DivPow X Y :=
  ⟨1, fun i => by simpa using h i⟩

lemma refl (X : Reg ι) : DivPow X X := of_dvd fun _ => dvd_rfl

lemma trans (h : DivPow X Y) (k : DivPow Y Z) : DivPow X Z := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  exact ⟨m*n, fun i => by rw [pow_mul]; exact (hn i).trans (pow_dvd_pow_of_dvd (hm i) _)⟩

lemma equiv (e : ∀ i, X i ≃ Y i) : DivPow X Y :=
  of_dvd fun i => dvd_of_eq (Fintype.card_congr (e i))

lemma fst : DivPow X (X.prod Y) := by
  refine of_dvd fun i => ?_
  change _ ∣ Fintype.card (X i × Y i)
  rw [Fintype.card_prod]
  exact dvd_mul_right ..

lemma snd : DivPow Y (X.prod Y) := by
  refine of_dvd fun i => ?_
  change _ ∣ Fintype.card (X i × Y i)
  rw [Fintype.card_prod]
  exact dvd_mul_left ..

lemma prod (h : DivPow X Z) (k : DivPow Y Z) : DivPow (X.prod Y) Z := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  refine ⟨n + m, fun i => ?_⟩
  change Fintype.card (X i × Y i) ∣ _
  rw [Fintype.card_prod, pow_add]
  exact mul_dvd_mul (hn i) (hm i)

lemma join (h : DivPow Z X) : DivPow (X.prod Z) X := (.prod (.refl _) h)

lemma exponent {p : ℕ} (h : DivPow X Y) (hp : p.Prime) {i : ι} {k : ℕ}
    (hc : Fintype.card (Y i) = p ^ k) :
    ∃ n : ℕ, Fintype.card (X i) = p ^ n := by
  obtain ⟨m, hm⟩ := h
  have e := hm i
  rw [hc, ← pow_mul] at e
  obtain ⟨n, -, en⟩ := (Nat.dvd_prime_pow hp).mp e
  exact ⟨n, en⟩

lemma powered {p : ℕ} (h : DivPow X Y) (hp : p.Prime) (hc : Powered p Y) :
    Powered p X :=
  fun i => (hc i).elim fun _ e => h.exponent hp e

end DivPow

end OAI.NumberTheory.Transcendence.VolumeComparison

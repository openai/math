module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Alias
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Sail
public import OAI.NumberTheory.Langlands.LatticeModifications.DeepFill

/-!
# Crossing between terrains with a paid plate

This crossing is horizontal in the sense that it is in a single
episode year, on the very same spark series. A route to the west
shows that west payments are honored east; a route to the east
lets us do the same in reverse. So west *full* payments are still
full in the east by a sandwich argument, even in the case the eastward
journey needs an especially deep west berth: here we use the deep-fill
input to know these deeper west constraints buy no extra value.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Bridge

open CategoryTheory.Langlands

open Custodian Epic Mirror Supply Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {v w : ℕ → S.QuakeShape}
  {t : Terrain l v} {u : Terrain l w} {J : S.Jog} {j : ℕ} {f : Face}
  {M : Type*} {N : Type*}

def mooring (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma mooring_le_one (n) : mooring n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

variable (t u J)

def West (Z : Finset ℕ) : Prop :=
  ∀ n, ∃ m, ∀ y : u.venue.Pose Z, y.Tier n → y.Moored n →
    ∃ x : t.venue.Pose Z, x.Tier m ∧ x.Moored m ∧ Terrain.Hashes (fun _ => J) x y

def Across (Z : Finset ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ n, ∃ m, ∀ x : t.venue.Pose Z, x.Tier n → x.Anchored (d n) n →
    ∃ y : u.venue.Pose Z, y.Tier m ∧ y.Moored m ∧ Terrain.Hashes (fun _ => J) x y

variable {t u J}
  {I : Type} (U : UFrame I) (q : Fuel)
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S D (z i) (g i) (b i)) {A : Badges}
  (r : t.poses A → M) (s : u.poses A → N)

abbrev cargo := Spark.crate k U (fun _ => t) q A (fun _ => r)

def anchorage (d : ℕ → ℝ) (i : I) (n : ℕ) : Set ((cargo U q k r).stall i).Pose :=
  {x : t.poses A | t.Allows (A.withZoom (z i)) n x ∧ x.Anchored (d n) n}

abbrev berth (d) := retier (cargo U q k r) (anchorage U q k r d)
abbrev deep (d : ℝ) := berth U q k r (fun _ => d)

lemma sized (h : A.face ⊆ f) : Sized (cargo U q k r) (cargo U q k s) := by
  obtain ⟨L, pos, cl⟩ := Terrain.unit_le_constant_mul t u f
  refine ⟨L, zero_lt_one.trans_le pos, .of_forall ?_⟩
  intro i
  let c := ((k i).stamp A)
  let a := A.withZoom (z i)
  change 1 * (c.factor * t.unit q.gears a) ≤ L * (1 * (c.factor * u.unit q.gears a))
  rw [one_mul, one_mul, mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (cl _ _ h _) c.pos.le

variable {a : M → ℝ} {e : N → ℝ}

def Fill (a : M → ℝ) : Prop :=
  ∀ d : ℝ, 1 ≤ d → (deep U q k r d).Healthy →
    (deep U q k r d).value a = (cargo U q k r).value a

lemma alias_deep (hp : (cargo U q k r).Healthy) (rm : (cargo U q k r).Room a)
    (fill : Fill U q k r a) {d : ℝ} (hd : 1 ≤ d) :
    Alias (cargo U q k r) a (deep U q k r d) a := by
  let p := cargo U q k r
  let v := anchorage U q k r (fun _ => d)
  have sub : ∀ i n, v i n ⊆ (p.stall i).tier n := by
    rintro i n x ⟨y, z⟩
    exact ⟨y, z.mono ((mooring_le_one n).trans hd) le_rfl⟩
  have mono : ∀ i, Monotone (v i) := by
    rintro i n m le x ⟨y, z⟩
    exact ⟨y.mono (Finset.Subset.refl _) le, z.mono le_rfl le⟩
  exact retier_alias sub mono hp rm (fill d hd (retier_healthy sub mono hp))

structure Terms (D : Vox R p C) (f : Face) (J : S.Jog) (r : t.poses A → M) (s : u.poses A → N)
    (a : M → ℝ) (e : N → ℝ) : Prop where
  echo : D.choir.Echo
  cov : Covers f t u (fun _ => J) A.slots
  sub : A.face ⊆ f
  fees {x y} : Terrain.Hashes (fun _ => J) x y → a (r x) = e (s y)

variable {r s}

lemma Terms.seed (h : Terms D f J r s a e) {x : t.poses A} {y : u.poses A}
    (rel : Terrain.Hashes (fun _ => J) x y) (i : I) :
    ((cargo U q k r).stall i).seed x = ((cargo U q k s).stall i).seed y :=
  congrArg ((k i).stamp A).red
    ((h.cov.echo rel).rect h.echo (Finset.Subset.refl _) h.sub _)

lemma Terms.west (h : Terms D f J r s a e) (wst : West t u J A.slots) :
    Faces (cargo U q k r) a (cargo U q k s) e := by
  intro n
  obtain ⟨m, go⟩ := wst n
  refine ⟨m, .of_forall fun i => ⟨rfl, rfl, ?_⟩⟩
  rintro (y : u.poses A) ⟨⟨ty, ay⟩, my⟩
  obtain ⟨x, tx, mx, rel⟩ := go y ty my
  exact ⟨x, ⟨⟨tx, rel.offset.symm ▸ ay⟩, mx⟩, h.seed U q k rel i, h.fees rel⟩

lemma Terms.east (h : Terms D f J r s a e) {d} (est : Across t u J A.slots d) :
    Faces (cargo U q k s) e (berth U q k r d) a := by
  intro n
  obtain ⟨m, go⟩ := est n
  refine ⟨m, .of_forall fun i => ⟨rfl, rfl, ?_⟩⟩
  rintro (x : t.poses A) ⟨⟨tx, ax⟩, mx⟩
  obtain ⟨y, ty, my, rel⟩ := go x tx mx
  exact ⟨y, ⟨⟨ty, rel.offset ▸ ax⟩, my⟩, (h.seed U q k rel i).symm, (h.fees rel).symm⟩

omit [GenericKit] in
private lemma resized {U : UFrame I} {X : Wire g} {p : Crate U g M X}
    {q : Crate U g N X} {d}
    (h : Sized p q) : Sized (retier p d) q := h

lemma Terms.alias (h : Terms D f J r s a e) (slots : A.slots = {j})
    (route : Routes t u J j)
    (hp : (cargo U q k r).Healthy) (rm : (cargo U q k r).Room a)
    (fill : (v j).Ordinary → Fill U q k r a) :
    Alias (cargo U q k r) a (cargo U q k s) e := by
  have l := sized U q k r s h.sub
  have wst := h.west U q k (slots.symm ▸ route.west)
  rcases route.east with cheaply|⟨ord, d, hd, costly⟩
  · exact Alias.both wst (h.east U q k (d := mooring) (slots.symm ▸ cheaply)) l
  · exact Alias.sandwich wst (h.east U q k (d := fun _ => d) (slots.symm ▸ costly))
      (resized l) (alias_deep U q k r hp rm (fill ord) hd)

variable [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {U k} [U.CI] {H : Fleet R p} {fit : l.Quake → Prop} {P : Legend.Patch l}
  {mask : Badges} {σ : Type} {L : Legend l v {j} σ} {f₀ : Face}

theorem portable [SailKit] (fill : H.DeepFill fit P) (echo : D.choir.Echo)
    (path : Path f t u (fun _ => J) {j})
    (fitted : ∀ i ∈ f₀.slots, fit (t.venue.quake i))
    (morning : Spark.Morning k U H f₀ (fun _ => t) t mask)
    (op : P.OpenAt L t.venue)
    (slots : A.slots = {j}) (face : A.face ⊆ f) (sub : A ⊆ mask)
    {a : L.O.Fee} (ha : L.O.Valid a)
    (fees : ∀ {x : t.poses A} {y}, Terrain.Hashes (fun _ => J) x y →
      a (L.loc x) = e (s y)) :
    let p := Spark.wallet k U (fun _ => t) (H.ore S) L A
    p.crate.Healthy → p.crate.Room a →
    Portable p a (Spark.reg k U (fun _ => u) (H.ore S) A (fun _ => s)) e := by
  intro p hp rm
  let r : t.poses A → L.O.S := L.loc
  have h : Terms D f J r s a e := ⟨echo, slots.symm ▸ JogKit.covers path, face, fees⟩
  have z := h.alias U (H.ore S) k slots (SailKit.routes path) hp rm
    (fun ord => fill fitted morning ord L op sub slots hp a rm ha)
  exact z.portable (fun i => (k i).send A)

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Bridge

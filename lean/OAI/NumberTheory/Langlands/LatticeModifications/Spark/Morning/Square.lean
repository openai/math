module

public import OAI.NumberTheory.Langlands.Star
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Square
import OAI.NumberTheory.Langlands.LatticeModifications.DoubleFare

/-!
# Square of disjoint pose registers
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Spark

open CategoryTheory.Langlands

open Epic Mirror Custodian Filter

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {A B E : Badges} {I : Type}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {V : ∀ i, Vocalist R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  {k : ∀ i, Spark S (V i).vox (z i) (g i) (b i)}
  {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {M : Type*} {N : Type*} {P : Type*}
  {a : ∀ i, (T i).poses A → M} {s : ∀ i, (T i).poses B → N} {j : ∀ i, (T i).poses E → P}
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {H : Fleet R p} {f : Supply.Face} {mask : Badges}

lemma Morning.square
    (m : Morning k U H f T t mask) (sol : Solvent k U T t (H.ore S) mask)
    (w : CatWords A B E) (d : Disjoint A.slots B.slots)
    (ha : A.Nonempty) (hb : B.Nonempty) (incl : E ⊆ mask)
    (iso : ∀ᶠ i in U.f, ((b i).mul A B E).IsIso)
    {o : P → M} {r : P → N}
    (h : ∀ᶠ i in U.f, Venue.Pose.ProjectsSites (a i) (s i) (j i) o r) :
    (reg k U T (H.ore S) A a).Square
      (reg k U T (H.ore S) B s) (reg k U T (H.ore S) E j)
      (fun i => (b i).mul A B E) o r where
  revenue := by
    refine ⟨_, _, sol.reg_fiscal (w.left.trans incl) ha a,
      sol.reg_fiscal (w.right.trans incl) hb s, fun _ _ hab => ?_⟩
    obtain ⟨_,_,ud,vd,deep,ub,vb⟩ := hab.depth
    exact m.revenue sol w d ha hb incl h ud vd hab.nn hab.nn' ub vb deep
  fiscal := ⟨_, sol.reg_fiscal incl (ha.mono w.left) j⟩
  blend := ⟨_, reg_blend a s j (m.mono incl).good w w.slots_left w.slots_right _
    (h.mono fun _ hi => hi.alone _ _)⟩
  unit := by
    filter_upwards [m.good] with i hi
    let q := H.ore S
    change ((k i).stall (T i) q A (a i)).unit * ((k i).stall (T i) q B (s i)).unit =
      ((k i).stall (T i) q E (j i)).unit
    rw [hi.unit _ (w.left.trans incl), hi.unit _ (w.right.trans incl), hi.unit _ incl]
    exact (T i).bounty_mul _ _ w d
  iso := iso
  depth := by
    obtain ⟨x,hx,hh⟩ := m.width
    exact ⟨x,hx,hx.le,hh.mono fun _ hi => le_trans (one_mul x).le hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Spark

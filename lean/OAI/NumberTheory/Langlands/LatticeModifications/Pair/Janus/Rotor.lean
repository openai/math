module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Twist
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Extend
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize

/-! # Shared rotor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
open scoped Ac
open ActionA

def Shift {X Z : TriCat.{0}} (f : AF X.ac Z.ac) :=
  ∀ x j, Nonempty (IsoA (f (X.pack (X.shift x j)))
    (Z.pack (Z.shift (Z.unpack (f (X.pack x))) j)))



variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (regular S).ModData y F}
  {X Y Z : TriCat.{0}} {I J : Type*}
  {u : Album F X I} {v : Album F Y J}
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {b : Budget} {price : Price Z}
  {f : AF X.ac Z.ac} {g : AF Y.ac Z.ac}
  {E' : Ac.{0}} [Abel E'] [Measured E'] {e : AF E E'}

variable (m : u.SetUp z d r) (n : v.SetUp z d r)
  {t : p.Point → I} {t' : p.Point → J}

omit [Finite ι] [Abel E'] [Measured E'] in
lemma clear_raster (hf : Shift f) (R : Raster p Z E')
    (eyes : ∀ x, Eye u (t x) f e (R.view x)) :
    R.Pos (f m.stage.seed) := by
  intro x
  have valid : Above (u.view (t x)) 0 (X.unpack m.stage.seed) ∧
      Below (u.view (t x)) 0 (X.unpack m.stage.seed) :=
    m.adapted.pos (t x) (tUnit S)
  have gone (j) (h : IsZeroA (obs (u.view (t x)) (X.unpack m.stage.seed) j)) :
      IsZeroA (obs (R.view x) (Z.unpack (f m.stage.seed)) j) := by
    obtain ⟨w⟩ := hf (X.unpack m.stage.seed) j
    exact (e.map_isZero h).of_iso
      (((eyes x).app _).trans ((R.view x).iso w)).symm
  exact ⟨fun j h => gone _ (valid.1 j h), fun j h => gone _ (valid.2 j h)⟩

structure Rotor (m : u.SetUp z d r) (n : v.SetUp z d r)
    (f : AF X.ac Z.ac) (g : AF Y.ac Z.ac) (e : AF E E')
    (b : Budget) (price : Price Z) (t : p.Point → I) (t' : p.Point → J)
    (δ : ∀ x, IsoA (u.wire (t x)) (v.wire (t' x))) where
  R : Raster p Z E'
  projects : (R.screen b).Projects price
  a x : Eye u (t x) f e (R.view x)
  c x : Eye v (t' x) g e (R.view x)
  seat : AI (m.stage.cast.seq f) (n.stage.cast.seq g)
  comm (x h) :
    ((orbit m (a x)).app h).hom ≫ₐ (R.view x).map (seat.app h).hom =
      (((twirl d r (δ x)).post e).app h).hom ≫ₐ ((orbit n (c x)).app h).hom

theorem rotor_exists (hf : Shift f) (hg : Shift g)
    {δ : ∀ x, IsoA (u.wire (t x)) (v.wire (t' x))}
    (light : TwinLights u v t t' f g e b price (fun x => F.iso (δ x))) :
    Nonempty (Rotor m n f g e b price t t' δ) := by
  obtain ⟨R, seat, projects, h⟩ := light
  choose a c h using fun i => eyes seat (δ i) (h i)
  have det : ∀ k l : Mor (f m.stage.seed) (g n.stage.seed),
      (∀ x, (R.view x).map k = (R.view x).map l) → k = l := by
    intro k l eqv
    apply projects.good.hom_ext ((R.pos b _).mpr (clear_raster m hf R a))
      ((R.pos b _).mpr (clear_raster n hg R c))
    intro i
    exact congrArg bipro.map (funext fun _ => eqv _)
  obtain ⟨σ, comm⟩ := extend_square (F := m.stage.cast.seq f) (G := n.stage.cast.seq g)
    (Pocket.generates d r m.shared.bank m.shared.gen) R.view det
    (fun x => orbit m (a x)) (fun x => orbit n (c x))
    (fun x => (twirl d r (δ x)).post e)
    (pivot m n seat)
    (fun x => orbit_pivot m n seat (δ x) (h x))
  exact ⟨⟨R, projects, a, c, σ, comm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus

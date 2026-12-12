module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PullbackComponents
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericRank
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent

/-!
# Through a point

Through a pair of compatible complex points, find a corner
at bounded degree cost, using the fiber count after taking
a summand of the ordinary fiber product.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems

variable {W H Z Y : Hall}

lemma scalar_of_integral (Y : Hall) {x : Y.A} (hx : IsIntegral ℚ x) :
    ∃ c, algebraMap Y.E Y.A c = x :=
  Geometric.scalar Y.geometric hx.tower_top

/-- Point compatibility automatically makes a ring hom into a Hom. -/
lemma hom_of_point (x : H.Pt) (y : Y.Pt)
    (f : H.A →+* Y.A) (e : y.toRingHom.comp f = x.toRingHom) :
    ∃ g : Hom Y H, g.ψ = f ∧ g.pt y = x := by
  obtain ⟨le,st⟩ := Geometric.includes Y.geometric y.toRingHom y.commutes
    (f.comp (algebraMap H.E H.A)) (fun r => (RingHom.congr_fun e _).trans (x.commutes r))
  exact ⟨⟨f,le,st⟩,rfl,Sol.ext (RingHom.congr_fun e)⟩

lemma Weld.generates {W H Z X : Type} [CommRing W] [CommRing H] [CommRing Z] [CommRing X]
    {w : W →+* H} {f : W →+* Z} {i : H →+* X} {j : Z →+* X}
    (p : Weld w f i j)
    (s : Subring X) (l : ∀ x, i x ∈ s) (r : ∀ x, j x ∈ s)
    (x : X) : x ∈ s := by
  obtain ⟨g,gi,gj⟩ := p.lift (i.codRestrict s l) (j.codRestrict s r)
    (RingHom.ext fun x => Subtype.ext (RingHom.congr_fun p.comm x))
  have eq : s.subtype.comp g = RingHom.id _ :=
    p.uniq (by rw [RingHom.comp_assoc, gi]; rfl) (by rw [RingHom.comp_assoc, gj]; rfl)
  have h : (g x : X) = x := RingHom.congr_fun eq x
  exact h ▸ (g x).property

/-- If colored even without fixing the higher constants, bound field costs. -/
private lemma field_cost (b : Hom Y Z) (eb : b.ψ.Etale) {D : ℕ} (col : Colors b.ψ D) :
    Module.finrank ℚ Y.E ≤ D * Module.finrank ℚ Z.E := by
  let := b.ψ.toAlgebra
  have : Algebra.Etale Z.A Y.A := eb
  let := (IntermediateField.inclusion b.le).toAlgebra
  let := Algebra.compHom Y.A (algebraMap Z.E Y.E)
  have : IsScalarTower Z.E Y.E Y.A := .of_algebraMap_eq' rfl
  have : IsScalarTower Z.E Z.A Y.A := .of_algebraMap_eq fun x => (b.comm x).symm
  have : FiniteDimensional Z.E Y.E := .of_restrictScalars_finite ℚ _ _
  rw [← Module.finrank_mul_finrank ℚ Z.E Y.E, mul_comm]
  apply Nat.mul_le_mul_right
  rw [← Nat.cast_le (α := Cardinal)]
  exact (Geometric.cost Z.geometric (IsScalarTower.toAlgHom Z.E Y.E Y.A)).trans
    (Colors.rank_le col)

/-- Any complex point of a smooth affine lies on a hall obtained as a summand. -/
lemma hall_of_smooth {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {X : Type} [CommRing X] [Algebra K X] [Algebra.Smooth K X] (x : X →ₐ[K] ℂ) :
    ∃ (Y : Hall) (g : X →+* Y.A),
      Clopen g ∧ Y.a.toRingHom.comp g = x.toRingHom := by
  let := x.toAlgebra
  obtain ⟨A, _, _, _, cl, _, ⟨y⟩⟩ := Rocks.of_prerequisites.summand (E := K) (A := X) (B := ℂ)
  let := Algebra.compHom A (algebraMap K X)
  have : IsScalarTower K X ℂ := .of_algebraMap_eq fun r => (x.commutes r).symm
  have : IsScalarTower K X A := .of_algebraMap_eq' rfl
  have : Algebra.Smooth K A := .comp K X A
  obtain ⟨L, _, _, fd, sm, geo, -, scalar⟩ := Geometric.polish (y.restrictScalars K)
  let := Algebra.compHom A (algebraMap ℚ L)
  let Y : Hall := ⟨L,A,geo,⟨y.toRingHom,scalar⟩⟩
  exact ⟨Y, _, cl, RingHom.ext y.commutes⟩

theorem corner_through (w : Hom H W) (f : Hom Z W) (ew : w.ψ.Etale)
    {D : ℕ} (col : Colors w.ψ D)
    (h : H.Pt) (z : Z.Pt) (e : w.pt h = f.pt z) :
    ∃ (Y : Hall) (u : Hom Y H) (b : Hom Y Z),
      Corner w f u b ∧ u.pt Y.a = h ∧ b.pt Y.a = z ∧
      Module.finrank ℚ Y.E ≤ D * Module.finrank ℚ Z.E := by
  obtain ⟨X, _, i,j,p,ej⟩ := Weld.exists_etale ew f.ψ
  let := j.toAlgebra
  have : Algebra.Etale Z.A X := ej
  let := Algebra.compHom X (algebraMap Z.E Z.A)
  have : IsScalarTower Z.E Z.A X := .of_algebraMap_eq' rfl
  have : Algebra.Smooth Z.E X := .comp Z.E Z.A X
  obtain ⟨x,xi,xj⟩ := p.lift h.toRingHom z.toRingHom (congrArg Sol.toRingHom e)
  let pt : X →ₐ[Z.E] ℂ := ⟨x,fun c => (RingHom.congr_fun xj _).trans (z.commutes c)⟩
  obtain ⟨Y,g,cx,yg⟩ := hall_of_smooth pt
  change _ = x at yg
  obtain ⟨u,eu,uh⟩ := hom_of_point h Y.a (g.comp i) (by rwa [← RingHom.comp_assoc, yg])
  obtain ⟨b,eb,bz⟩ := hom_of_point z Y.a (g.comp j) (by rwa [← RingHom.comp_assoc, yg])
  have comm : u.ψ.comp w.ψ = b.ψ.comp f.ψ := by
    rw [eu,eb,RingHom.comp_assoc,RingHom.comp_assoc,p.comm]
  have et : b.ψ.Etale := by rw [eb]; exact etale_comp ej cx.etale
  have gen (s : Subring Y.A) (l : ∀ r, u.ψ r ∈ s) (r : ∀ r, b.ψ r ∈ s) (t : Y.A) : t ∈ s := by
    rw [eu] at l
    rw [eb] at r
    obtain ⟨v,rfl⟩ := cx.surj t
    exact p.generates (s.comap g) l r v
  refine ⟨Y,u,b,Corner.of_gen ew (Hom.ext comm) et (fun s _ => gen s), uh,bz,field_cost b et ?_⟩
  intro F _ _
  obtain ⟨color,sep⟩ := col F
  refine ⟨fun a => color (a.comp u.ψ), fun a b' r v => ?_⟩
  have l : a.comp u.ψ = b'.comp u.ψ := sep _ _ (by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,comm,← RingHom.comp_assoc,r,
      RingHom.comp_assoc]) v
  exact RingHom.ext (gen (a.eqLocus b') (RingHom.congr_fun l) (RingHom.congr_fun r))

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

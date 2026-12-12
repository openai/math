module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorStaircase
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison
public import OAI.NumberTheory.Transcendence.Deep.Frob.Integral
import OAI.NumberTheory.Transcendence.Geo.Katz.Residue

/-!
# The channel from integral Frobenius to detection

We arrive at a cofinite-primes criterion, with no further arithmetic or
geometric hypotheses on Box or on the cube point. It avoids any
separate calculation on the absolute Galois/étale side; one needs just
to know the operator in question is the integral Frobenius after
passing to frames (see `Channel`).

The coordinate systems used in the proof:

* Rational basis `d` of `(Cell.single X).HD` (via a cell for alignment
  with the general comparison interfaces).
* Extend via rational → local cartesian square to a basis of
  `(sprig G).HD`, `G` over ℚp. We compute coordinates here.
* Integral classes are in seed cohomology (`hcell` on singleton diagram)
  of `Z` over ℤp. `transfer` puts them in G cohomology.
* `Channel` gives the operator via `φN` on `(sprig Z).HN` (naïve theory),
  which maps to `(sprig G).HD`. `channel_coord` transfers this formula
  to seed coordinates of Z.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry LogSch LogFam Opposite Vertex Geo Cell Module

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

open Deep.Crys

variable {n : ℕ} {I : Type} {p : Nat.Primes}
    {B : Box n} {X : SchFT ℚ} {x : X.X.pt (B.R (full n))}

namespace Staircase

variable (r : Staircase B X x p)

def transfer (i : ℤ) :
    SeedH r.Z i →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] (sprig r.G).HD i :=
  (bloom r.G i).comp (r.zg.edge i)

lemma transfer_eq (i : ℤ) (v) :
    r.transfer i v = (sprig r.G).fromN i
      (r.zg.path.pullN i (sprout r.Z i v)) :=
  (congrArg ((sprig r.G).fromN i) (r.zg.path_sprout i v)).symm

lemma transfer_put (i : ℤ) (a) :
    r.transfer i (put r.Z i (r.wz.sheet i a)) =
      r.xg.toSingle.pullD i (sheetClass X i (r.wx.sheet i a)) := by
  rw [Link.toSingle_sheetClass, square_sheet, transfer, LinearMap.comp_apply, Link.edge_put]

variable [Fintype I]

def coords (i : ℤ) (b : Basis I ℚ_[p] ((sprig r.G).HD i)) :
    SeedH r.Z i →ₗ[ℤ_[p]] (I → ℚ_[p]) where
  __ := b.equivFun.toLinearMap.comp (r.transfer i)
  map_smul' c v := by
    change b.equivFun (r.transfer i (c • v)) = _
    rw [LinearMap.map_smulₛₗ, map_smul, IsScalarTower.algebraMap_smul]
    rfl

lemma coords_apply (i : ℤ) (b : Basis I ℚ_[p] ((sprig r.G).HD i)) (v j) :
    r.coords i b v j = b.repr (r.transfer i v) j := by
  change b.equivFun _ j = _
  rw [Basis.equivFun_apply]

lemma coords_put (ι : ℚ_[p] →+* ℂ)
    (i : ℤ) (d : Basis I ℚ ((Cell.single X).HD i))
    (bc : IsBC (algebraMap ℚ ℚ_[p]) (r.xg.toSingle.pullD i)) (a j) :
    ι (r.coords i (bc.basis d) (put r.Z i (r.wz.sheet i a)) j) =
      (d.repr (sheetClass X i (r.wx.sheet i a)) j : ℂ) := by
  rw [coords_apply, transfer_put, Katz.repr_bc]
  simp

lemma coords_bc [CohFacts] [DRComparison] (ι : ℚ_[p] →+* ℂ)
    (i : ℤ) (b : Basis I ℚ_[p] ((sprig r.G).HD i)) :
    IsBaseChange ℚ_[p] (r.coords i b) := by
  have h : (algebraMap ℤ_[p] ℚ_[p]).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat _ (nonZeroDivisors ℤ_[p])
  have k : Function.Bijective (bloom r.G i) :=
    ((sprig r.G).fromN_bijective ι (fun _ => r.goodG.1) i).comp (sprout r.G i).bijective
  have tr : IsBC (algebraMap ℤ_[p] ℚ_[p]) (r.transfer i) :=
    ((IsBC.iff_bijective_id _).mpr k).comp (r.zg.edge_bc h i)
  have h' : IsBC (algebraMap ℤ_[p] ℚ_[p]) (r.coords i b) :=
    (IsBC.of_linearEquiv b.equivFun).comp tr
  exact h'.isBaseChange

/-! ### Transition to finite levels -/

def padLevel (p : Nat.Primes) (s : ℕ) : Pad p.val (ZMod (p.val^s)) where
  nil := ⟨s, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  φ := .id _
  modp x := by
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    simpa using map_dvd (mod (p := p) s) ((Power.zp p.val).modp z)

def testPull (i : ℤ) (s : ℕ) : SeedH r.Z i →+ (B.Qcx p s).H i :=
  ((r.q s).testPull _ i).comp ((r.zl s).edge i).toAddMonoidHom

lemma testPull_rep {o : Op}
    (ψ : AbsPhi o (Power.zp p.val) (shape r.Z) seed ((n:ℤ)+1))
    (s k : ℕ) (a : Sheet r.W ((n:ℤ)+1)) :
    B.QRep p
      (r.testPull _ s (ψ.φ^[k] (put r.Z _ (r.wz.sheet _ a))))
      (B.finiteImage p (r.readingForm a) s k) := by
  have h : HasCoord (unitFam (r.level s)) :=
    HasCoord.ofSFT (fun _ => (r.good_level s).1)
  have c : Function.Semiconj ((r.zl s).edge ((n:ℤ)+1)) ψ.φ
      (o.frob (padLevel p s) h seed _) :=
    ψ.reduce_zp (padLevel p s) (r.zl s).total h
  change B.QRep p ((r.q s).testPull _ _ ((r.zl s).edge _ _)) _
  rw [c.iterate_right k, finite_put]
  exact (r.q s).rep_finiteImage _ o _ h
    (r.wl s).vertex (r.y.pt _) (r.q_full s) a.val a.property k

end Staircase

/-- Compatibility criterion. On any smooth projective model, in the
chosen frame, the given matrix describes the integral crystalline
Frobenius on that model's de Rham cohomology. -/
def Channel (X : SchFT ℚ) (i : ℤ) (d : Basis I ℚ ((Cell.single X).HD i))
    {p : ℕ} [Fact p.Prime] (ι : ℚ_[p] →+* ℂ) (F : Module.End ℂ (I → ℂ)) : Prop :=
  ∀ (Z : SchFT ℤ_[p]) (_ : Good (shape Z))
    (Y : Cell (SchFT ℚ_[p])) (_ : ∀ j, SP (Y.X j).π)
    (a : Along Y (Cell.single X) (Sp.map (algebraMap ℚ ℚ_[p]))) (_ : a.IsCart)
    (b : Along Y (sprig Z) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))) (_ : b.IsCart)
    (c : Basis I ℚ_[p] (Y.HD i)) (_ : ∀ j, c j = a.pullD i (d j)),
    ∃ (o : Op) (ψ : AbsPhi o (Power.zp p) (shape Z) seed i),
      let v := fun x j => ι (c.repr (Y.fromN i (b.pullN i x)) j)
      ∀ x, v (ψ.φN x) = F (v x)

namespace Staircase
variable [Fintype I] (r : Staircase B X x p) [DRComparison]

theorem channel_coord (i : ℤ) (d : Basis I ℚ ((Cell.single X).HD i))
    (ι : ℚ_[p] →+* ℂ) (F : Module.End ℂ (I → ℂ))
    (h : Channel X i d ι F) :
    ∃ (o : Op) (ψ : AbsPhi o (Power.zp p.val) (shape r.Z) seed i),
      let b := (r.xg.cart_toSingle.isBC_pullD ι i).basis d
      ∀ v, (fun j => ι (r.coords i b (ψ.φ v) j)) = F (fun j => ι (r.coords i b v j)) := by
  have bc := r.xg.cart_toSingle.isBC_pullD ι i
  obtain ⟨o,ψ,hψ⟩ := h r.Z ⟨fun _ => r.goodZ.1, fun _ => r.goodZ.2⟩
    (sprig r.G) (fun _ => r.goodG)
    r.xg.toSingle r.xg.cart_toSingle r.zg.path r.zg.cart_path
    (bc.basis d) (bc.basis_apply d)
  refine ⟨o,ψ,fun v => ?_⟩
  have e : ψ.φN (sprout _ _ v) = sprout _ _ (ψ.φ v) := ψ.φN_symm v
  specialize hψ (sprout _ _ v)
  rw [e] at hψ
  simp only [coords_apply, transfer_eq]
  exact hψ

include r in
theorem detects [CohFacts] (d : Basis I ℚ ((Cell.single X).HD ((n:ℤ)+1)))
    (ι : ℚ_[p] →+* ℂ) (F : Module.End ℂ (I → ℂ))
    (h : Channel X _ d ι F) :
    Detects ι (n+1) F (B.pairs X x d) := by
  obtain ⟨o,ψ,hψ⟩ := r.channel_coord _ d ι F h
  have bc := r.xg.cart_toSingle.isBC_pullD ι ((n:ℤ)+1)
  rw [r.span_pairs]
  refine B.detects p ι (r.coords _ (bc.basis d)) (r.coords_bc ι _ _)
    ψ.φ F hψ (fun s _ => r.testPull _ s) _ ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨put r.Z _ (r.wz.sheet _ a), r.readingForm a, 1, one_ne_zero, ?_, ?_,
    fun s _ k => r.testPull_rep ψ s k a⟩
  · rw [one_smul]
    exact funext (r.coords_put ι _ d bc a)
  · intro j
    rw [one_mul, readingForm_read]
    rfl

end Staircase

open Filter

theorem Box.detects_eventually [Spread.BasicFacts.{0}] [CohFacts] [DRComparison]
    (B : Box n) (X : SchFT ℚ) (good : SP X.π)
    (x : X.X.pt (B.R (full n))) (hx : B.Faces x) [Fintype I]
    (d : Basis I ℚ ((Cell.single X).HD ((n:ℤ)+1))) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : ℚ_[p] →+* ℂ, ∀ F,
      Channel X _ d ι F → Detects ι (n+1) F (B.pairs X x d) := by
  filter_upwards [Staircase.eventually B X x hx good] with p ⟨r⟩
  exact r.detects d

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

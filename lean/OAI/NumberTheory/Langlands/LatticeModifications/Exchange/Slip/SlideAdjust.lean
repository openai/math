module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlideOverlap
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Pick.SlidePick
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlopeIdeal
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.NumberTheory.Langlands.WittVector.LocalRing
import OAI.NumberTheory.Langlands.BallField

/-!
# Adjustment of pointwise modification to an adapted pair on finite covers
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (c : P.Panel → Tag p K)

local notation "W" T:max => WittVector p (ball T)
local notation "R" T:max => Frame p (Ban K T)
local notation "ι" T:max => algebraMap (W T) (R T)
local notation "W₀" => WittVector p (unitBall K)
local notation "R₀" => Frame p K
local notation "i₀" => algebraMap W₀ R₀

private lemma unit_local {I : Type} [Finite I] (d : I → W A)
    (h : ∀ x : A.pt, ∃ i, IsUnit (WittVector.map (eval x) (d i))) :
    A.Locally fun _ f => ∃ i, IsUnit (WittVector.map (map f) (d i)) := by
  obtain ⟨b,hb,hb'⟩ := NormedField.exists_norm_lt_one K
  let t := A.includeBall ⟨b,hb'.le⟩
  have ht : IsUnit t.val :=
    (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hb)).map (algebraMap K (Ban K A))
  refine (winner t ht (Set.finite_range fun i => (d i).coeff 0)).mono ?_
  rintro B f ⟨a,ha,w⟩
  have good (x : B.pt) : ‖eval x (map f a)‖ = 1 := by
    obtain ⟨i,hi⟩ := h (x.comp f)
    refine unitBall.isUnit_iff.mp (isUnit_of_dvd_unit (map_dvd (eval x)
      (w _ (.inr ⟨i,rfl⟩))) ?_)
    simpa [WittVector.isUnit_iff_coeff_zero] using hi
  rcases ha with g|⟨i,rfl⟩
  · obtain ⟨x⟩ : Nonempty B.pt := Affinoid.nonempty_pt K
    have e := good x
    rw [g,map_include,eval_include] at e
    exact (hb'.ne e).elim
  obtain ⟨s,hs,e⟩ := reciprocal (map f ((d i).coeff 0)).val fun x => (good x).ge
  refine ⟨i,(WittVector.isUnit_iff_coeff_zero _).mpr ?_⟩
  rw [WittVector.map_coeff]
  exact isUnit_iff_exists_inv.mpr ⟨⟨s,hs⟩,Subtype.ext e⟩

variable {m : ℕ} {C : Type} (r : Step m C) (k : P.Panel)
  (L M : Coset m C (WittVector p A.ball) (Frame p (Ban K A)))

local notation "ε" x:max => sample π c x
local notation "εG" x:max => Gauge.map (Tags.Hom.ambient (ε x))

private lemma adjust_down (hd : r.down)
    (h : ∀ x : A.pt, r.Modifies ((Tags.ofTag P π c).z k)
      ((sample π c x).coset L) ((sample π c x).coset M)) :
    A.Locally fun B f => r.Modifies ((B.tags π c).z k)
      ((along π c f).coset L) ((along π c f).coset M) := by
  classical
  obtain ⟨v,rfl⟩ := Coset.mk_surjective L
  obtain ⟨w,rfl⟩ := Coset.mk_surjective M
  have : IsLocalRing W₀ := WittVector.isLocalRing ..
  have facts (x) := Pick.facts r hd Frame.algebraMap_injective
    rfl (x := (εG x) v) (y := (εG x) w) (h x)
  let z := matrix (v⁻¹*w) r.factor
  have ew (x) : (ε x).ambient.mapMatrix z =
      matrix (((εG x) v)⁻¹ * (εG x) w) r.factor := by
    rw [← map_inv,← map_mul]; rfl
  have ea (i j) : ∃ a, (ι A) a = z i j := by
    apply integral
    intro x
    obtain ⟨a,ha⟩ := (facts x).1
    exact ⟨_, Matrix.ext_iff.mpr (ha.trans (ew x).symm) i j⟩
  choose a ha using ea
  let v₀ := Matrix.of a
  have spec (x) := (facts x).2 ((ε x).base.mapMatrix v₀) (by
    rw [← ew]
    exact Matrix.ext fun i j => ((ε x).square _).symm.trans (congrArg _ (ha i j)))
  refine (unit_local (fun σ => (Pick.pick r v₀ σ).det) ?_).mono ?_
  · intro x
    obtain ⟨σ,hσ⟩ := (spec x).1
    exact ⟨σ, by rw [RingHom.map_det,Pick.map_pick]; exact hσ⟩
  rintro B f ⟨σ,hσ⟩
  let g := along π c f
  have good : IsUnit (g.base.mapMatrix (Pick.pick r v₀ σ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [← RingHom.map_det]; exact hσ)
  let u : Gauge m C (W B) := Function.update 1 r.factor good.unit
  refine (r.modifies_mk _ (Gauge.map g.ambient v) (Coset.mk _ (Gauge.map g.ambient w))).mpr
    ⟨u, coset_ext_sample π c fun y => ?_⟩
  dsimp only [Tags.Hom.coset]
  rw [Coset.map_mk,Coset.map_mk,map_mul,map_mul,r.map_diag,(ε y).z]
  have square : (εG y) (Gauge.map (ι B) u) = Gauge.map i₀ (Gauge.map (ε y).base u) :=
    funext fun _ => Units.ext (Matrix.ext fun _ _ => (ε y).square _)
  rw [square]
  have hx := (spec (y.comp f)).2 (Gauge.map (ε y).base u) σ
  rw [sample_along] at hx
  apply hx
  have ueq : matrix u r.factor = g.base.mapMatrix (Pick.pick r v₀ σ) := by simp [u,matrix_apply]
  rw [matrix_map,MatFamily.map_apply,ueq,← Pick.map_pick]
  rfl

private lemma reverse {U V : Type} [CommRing U] [CommRing V] [Algebra U V]
    {X Y : Coset m C U V} {z : Vˣ} (h : r.Modifies z X Y) :
    r.rev.Modifies z Y X := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨_,rfl,by rw [r.diag_rev,mul_inv_cancel_right]⟩

public lemma adjust
    (h : ∀ x : A.pt, r.Modifies ((Tags.ofTag P π c).z k)
      ((sample π c x).coset L) ((sample π c x).coset M)) :
    A.Locally fun B f => r.Modifies ((B.tags π c).z k)
      ((along π c f).coset L) ((along π c f).coset M) := by
  by_cases w : r.down
  · exact adjust_down _ _ _ _ _ _ w h
  refine (adjust_down _ _ r.rev k M L (by simp [w]) (fun x => reverse r (h x))).mono ?_
  intro _ _ hx
  simpa using reverse _ hx

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

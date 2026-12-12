module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIBranches
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Shafarevich finiteness mechanism for complete intersections

The arithmetic step for the formats without exceptions. Given an
infinite sequence over a number field with common inertia and trace
constraints:

* take markings with common form matrix (over the complex numbers
  we have a connected family);
* get corresponding realization systems with common polarization data;
* by arithmetic systems finiteness, pass to a subsequence with
  polarized integral systems isomorphic;
* over the complex numbers, repetition up to projective equivalence,
  and moreover with the matching realized;
* such an equivalence descends to the number field.
-/

noncomputable section

open AlgebraicGeometry Matrix Filter

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Groups Cell

public theorem InFamily.assemblyStep [FamilySpec] : InFamily where
  cover K _ P _ := by
    obtain ⟨F⟩ := FamilySpec.family P K
    exact ⟨Unit, inferInstance, fun _ => F.U, fun _ => F.X, fun _ => F.smooth_U,
      fun _ => F.smooth, fun _ => F.proper, fun _ h =>
        ⟨(), _, F.point_section h, ⟨F.cart _ h⟩⟩⟩

variable {K : IntermediateField ℚ ℂ} [NumberField K] {P : Format}
  {n : Type} [DecidableEq n] [Fintype n]

local notation "inc" => algebraMap K ℂ

namespace FullInput
variable (I : FullInput K)

lemma hod_T {f : Eqns P K} (r : f.frame inc n) (z : HT) :
    (I.sys.obj r).T (.hod z) = (I.A.rule.obj r).T z := by
  rw [FrameRule.obj_T, FrameRule.obj_T, I.hod]

section Mark

variable [Geo.Comparison]

lemma tate : ∃ t : Sys K Unit, RSys.Reads (I.sys.reader inc) (GSys.tate inc) t :=
  ⟨_, (I.natural.reads (fun x : K => x.prop)
    (.ofB (Gm.hbBasis (Sp.pt inc) ℚ))).dual⟩

variable {b : Matrix n n ℚ} {f : Eqns P K} (i : Mark I.A (algebraMap K ℂ) b f)
  {q : ℚ} (scale : Scale I.A P (algebraMap K ℂ) q)

lemma polar {t} (ht : RSys.Reads (I.sys.reader inc) (GSys.tate inc) t) :
    (I.sys.obj i.r).IsPolarization (.hod weilParam) (t.linePow (- (P.m : ℤ))) (cx b) := by
  refine RSys.IsPolarization.of_reads ?_
    (I.natural.reads (fun x : K => x.prop) i.r) (ht.linePow _)
  rw [FrameRule.reader_inl, I.hod]
  exact i.gaugePolar

include scale in
lemma pure : (I.sys.obj i.r).PureWeight RI.hod P.m := by
  have h := (i.baseChange scale rfl).hodge.weight
  rw [i.baseChange_obj] at h
  intro z
  rw [I.hod_T]
  exact h z

lemma flag : (I.sys.obj i.r).F RI.hod = (i.baseChange scale rfl).flag := by
  rw [i.baseChange_flag]
  funext p
  simp only [Mark.flag, RSys.F, RSys.hodgePiece, I.hod_T, id_eq]

end Mark

open Arith

lemma bounded (f : ℕ → Eqns P K) (ℓ : Nat.Primes)
    (arith : ∀ᶠ p in cofinite, ∀ ι, HoldsAt f ℓ p ι) :
    ∃ (S : Ramification K) (Θ : Traces K ℓ), ∀ k (r : (f k).frame inc n),
      H.Bounded I.sys.Geometric ℓ S Θ (I.sys.obj r) := by
  classical
  let S : Ramification K := ⟨fun p ι => ¬ HoldsAt f ℓ p ι,
    arith.mono fun _ h ι => not_not.mpr (h ι)⟩
  let R (σ) := Set.range fun k => LinearMap.trace _ _ (CellGal.rho (f k).fiberCell ℓ P.m σ)
  let Θ : Traces K ℓ := fun _ _ σ => if h : (R σ).Finite then h.toFinset else ∅
  refine ⟨S, Θ, fun k r => ?_⟩
  obtain ⟨b, e⟩ := I.matrices r ℓ
  obtain ⟨geo, et⟩ := I.geometric r
  refine ⟨⟨geo, ?_⟩, ?_⟩
  · rintro σ ⟨p, ι, h, g, hg, eg⟩
    have id : CellGal.rho (f k).fiberCell ℓ P.m σ = LinearMap.id :=
      (not_not.mp h).1 k σ ⟨g, hg, eg⟩
    have one : (I.sys.obj r).rhoAdic ℓ σ = 1 :=
      Units.ext (by rw [← e, id, LinearMap.toMatrix_id]; rfl)
    rw [← et.map_rhoAdic, one, map_one]
  · intro p ι h σ hf
    rw [← e, ← LinearMap.trace_eq_matrix_trace]
    have fin : (R σ).Finite := (not_not.mp h).2 σ hf
    unfold Θ
    rw [dite_eq_left fin]
    exact (Set.Finite.mem_toFinset _).mpr ⟨k, rfl⟩

end FullInput

open Betti

public theorem Collision.assemblyStep [RealizationInput] [Geo.Comparison]
    [StiffGeometry] [FamilySpec] [OrbitSpec] [LineDetector] [LieRigidity]
    (p : ProjectiveRanks) (sl : VHS.Slice.{0}) : Collision where
  exists_equiv {K} _ {P} hP f good ℓ arith := by
    obtain ⟨I⟩ := RealizationInput.input K
    obtain ⟨hm, hr, hp⟩ := hP

    -- common markings
    obtain ⟨q, scale⟩ := exists_scale p I.A P (algebraMap K ℂ)
    obtain ⟨n, b, ⟨i₀⟩⟩ := Mark.exists_mark I.A (algebraMap K ℂ) (good 0)
    have markings k : Nonempty (Mark I.A (algebraMap K ℂ) b (f k)) :=
      (Mark.baseChange_iff (good k) scale rfl).mpr
        ((i₀.baseChange scale rfl).global ((good k).map _))
    let i k := (markings k).some
    let X k := I.sys.obj (i k).r

    -- isomorphic systems
    obtain ⟨t, ht⟩ := I.tate
    obtain ⟨S, Θ, bd⟩ := I.bounded (n := Fin n) f ℓ arith
    obtain ⟨u, mono, iso⟩ := extraction (I.finiteness.finite ℓ S Θ _) b X P.m _
      (fun k => ⟨bd k _, I.integral _ (i k).integral⟩)
      (fun k => I.pure (i k) scale) (fun k => I.polar (i k) ht)
    choose g hom isom using iso

    -- repetition over ℂ
    let j k := (i (u k)).baseChange scale rfl
    have carry k : Carries (cx (q • b)) (g k) (j k).flag ((X (u 0)).F RI.hod) := by
      have eq : cx (q • b) = q • cx b := by ext; simp [cx, Rat.smul_def]
      rw [eq, show (j k).flag = (X (u k)).F RI.hod from (I.flag _ scale).symm]
      refine carries_of_isHom (hom k) ?_ _
      rw [Matrix.mul_smul, Matrix.smul_mul, isom]
    obtain ⟨v, w, lt, rel⟩ := marked_repetition hm hr hp p sl j _ g carry

    -- descent
    refine ⟨_, _, mono lt, rel.descend (detects sl I.A hm hr hp ((good _).map _)) I.sys ?_⟩
    rw [map_mul, map_inv]
    exact (hom v).inv.comp (hom w)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI

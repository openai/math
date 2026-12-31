module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlideArc
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Pointwise presentations agree by a unique change of frame

This holds on any common affinoid test, and implies compatibility
on triple overlaps by freeness.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Gauge
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (c : P.Panel → Tag p K)

local notation "W" => WittVector p A.ball
local notation "R" => Frame p (Ban K A)
local notation "ι" => algebraMap W R
local notation "J" => Frame.ideal p (Ban K A)
local notation "ϵ" x:max => Frame.map (p:=p) _ (evalBd x)
local notation "ι₀" => algebraMap (WittVector p (unitBall K)) (Frame p K)

private lemma witness {z : Frame p (Ban K A)}
    {s : ℝ} (h : ∀ x : A.pt, ∃ a, (ϵ x) z - ι₀ a ∈ Frame.ideal p K s) :
    ∃ a, z - ι a ∈ J s := by
  obtain ⟨v,hv⟩ := Frame.approx z s
  suffices g : ∃ a, v - Laurent.of a ∈ Laurent.bracket p (Ban K A) s by
    obtain ⟨a,ha⟩ := g
    refine ⟨a,?_⟩
    rw [← sub_add_sub_cancel z (Frame.of v) (ι a)]
    exact add_mem hv (by rw [Frame.algebraMap_eq,← map_sub]; exact Frame.of_mem_ideal.mpr ha)
  apply (Laurent.exists_integral_mod _ _).mpr
  intro i hi
  apply (Ban.norm_le_iff (pRad_nonneg p s)).mpr
  intro x
  rw [show Ban.eval x _ = ((Laurent.map (eval x) v).digit i).val by
    simp; rfl]
  obtain ⟨a,ha⟩ := h x
  refine (Laurent.exists_integral_mod _ _).mp ⟨a,?_⟩ i hi
  have k := Frame.map_ideal (evalBd x) hv
  rw [one_mul,map_sub,Frame.map_of] at k
  rw [← Frame.of_mem_ideal,map_sub,← Frame.algebraMap_eq]
  exact Ideal.Quotient.eq.mp ((Ideal.Quotient.eq.mpr k).symm.trans (Ideal.Quotient.eq.mpr ha))

public lemma integral {z : Frame p (Ban K A)}
    (h : ∀ x : A.pt, ∃ a, ι₀ a = (ϵ x) z) :
    ∃ a, ι a = z := by
  choose a ha using fun s => witness (z:=z) (s:=s) (fun x =>
    (h x).imp fun a ha => by rw [ha,sub_self]; exact zero_mem _)
  obtain ⟨b,hb⟩ := bracket_complete a (fun {s t} le => by
    rw [← Frame.algebraMap_mem_ideal,map_sub]
    exact Ideal.Quotient.eq.mp
      ((Ideal.Quotient.eq.mpr (Frame.ideal_anti le (ha t))).symm.trans
        (Ideal.Quotient.eq.mpr (ha s))))
  refine ⟨b, sub_eq_zero.mp (Frame.sep (fun s => ?_))⟩
  rw [← sub_sub_sub_cancel_right _ _ (ι (a s))]
  exact sub_mem (by rw [← map_sub]; exact Frame.algebraMap_mem_ideal.mpr (hb s)) (ha s)

-- Same argument as private lift_gauge in Corner.
private lemma lift_gauge {U V : Type} [CommRing U] [CommRing V] {f : U →+* V}
    (hf : ∀ w, f w = 1 → IsUnit w)
    {g : Gauge n E V}
    (hg : ∀ e i j, ∃ w, f w = matrix g e i j)
    (hh : ∀ e i j, ∃ w, f w = matrix g⁻¹ e i j) :
    ∃ x, Gauge.map f x = g := by
  choose a ha using hg
  choose b hb using hh
  have unit (e) : IsUnit (Matrix.of (a e)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_of_mul_isUnit_left (y := (Matrix.of (b e)).det)
    apply hf
    rw [← Matrix.det_mul, RingHom.map_det, map_mul,
      show f.mapMatrix (Matrix.of _) = _ from Matrix.ext (ha e),
      show f.mapMatrix (Matrix.of _) = _ from Matrix.ext (hb e)]
    change ((g e).val * (g e)⁻¹.val).det = _
    simp
  refine ⟨fun e => (unit e).unit, ?_⟩
  exact funext fun e => Units.ext (Matrix.ext (ha e))

variable {m : ℕ} {C : Type}

private lemma core_sample
    {I : Ideal R} {L : Ideal (Frame p K)}
    {v w : Coset m C W R}
    (hu : ∀ a, ι a - 1 ∈ I → IsUnit a)
    (hj : ∀ z, (∀ x : A.pt, ∃ a, (ϵ x) z - ι₀ a ∈ L) → ∃ a, z - ι a ∈ I)
    (h : ∀ x, Coset.Close L ((sample π c x).coset v) ((sample π c x).coset w)) :
    Coset.Close I v w := by
  obtain ⟨v,rfl⟩ := Coset.mk_surjective v
  obtain ⟨w,rfl⟩ := Coset.mk_surjective w
  have u (v w : Gauge m C R) (t : ∀ x, Coset.Close L
      ((sample π c x).coset (Coset.mk _ v)) ((sample π c x).coset (Coset.mk _ w))) (e i j) :
      ∃ a, (Ideal.Quotient.mk I).comp ι a = matrix (Gauge.map (Ideal.Quotient.mk I) (v⁻¹*w)) e i j := by
    obtain ⟨a,ha⟩ := hj (matrix (v⁻¹*w) e i j) fun x => by
      obtain ⟨z,hz⟩ := Coset.close_mk.mp (t x)
      have k : Gauge.Congr L (Gauge.map (ϵ x) (v⁻¹*w)) (Gauge.map ι₀ z) := by
        rw [map_mul,map_inv,Gauge.Congr,map_mul,map_inv,inv_mul_eq_iff_eq_mul,← map_mul]
        exact hz.symm
      exact ⟨_,Gauge.congr_iff.mp k e i j⟩
    exact ⟨a,(Ideal.Quotient.eq.mpr ha).symm⟩
  obtain ⟨z,hz⟩ := lift_gauge (fun a ha =>
    hu a (Ideal.Quotient.eq.mp (ha.trans (map_one _).symm))) (u _ _ h)
    (by rw [← map_inv,mul_inv_rev,inv_inv]; exact u _ _ fun x => (h x).symm)
  refine Coset.close_mk.mpr ⟨z,?_⟩
  rw [Gauge.Congr,map_mul,← Gauge.map_comp_apply,hz,← map_mul,mul_inv_cancel_left]

public lemma coset_ext_sample {v w : Coset m C W R}
    (h : ∀ x, (sample π c x).coset v = (sample π c x).coset w) :
    v = w := by
  refine Coset.close_bot.mp (core_sample _ _ ?_ ?_ (fun x => Coset.close_bot.mpr (h x)))
  · intro a ha
    rw [Frame.algebraMap_injective
      ((sub_eq_zero.mp ha).trans (map_one ι).symm)]
    exact isUnit_one
  · intro z k
    obtain ⟨a,ha⟩ := integral (fun x => (k x).imp fun _ hx => (sub_eq_zero.mp hx).symm)
    exact ⟨a, sub_eq_zero.mpr ha.symm⟩

public lemma close_sample {v w : Coset m C W R}
    {s : ℝ} (hs : 0 < s) :
    Coset.Close (Tags.depth p (Ban K A) s) v w ↔
    ∀ x, Coset.Close (Tags.depth p K s) ((sample π c x).coset v) ((sample π c x).coset w) := by
  constructor
  · intro h x
    exact h.map _ _ _ (fun _ hz => show (ϵ x) _ ∈ _ from by
      simpa using Frame.map_ideal (evalBd x) hz)
  · apply core_sample _ _ _ (fun _ => witness)
    intro a ha
    rw [← map_one ι, ← map_sub, Frame.algebraMap_mem_ideal] at ha
    have hp : 0 < Real.log p := Real.log_pos
      (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    simpa using Ideal.mem_jacobson_bot.mp (bracket_le_jacobson (div_pos hs hp) ha) 1

public lemma ext_sample {v w : (A.tags π c).String}
    (h : ∀ x, v.map (sample π c x) = w.map (sample π c x)) :
    v = w :=
  Tags.String.ext
    (funext fun i => coset_ext_sample π c fun x => congrArg (fun s => s.lat i) (h x))
    (funext fun i => coset_ext_sample π c fun x => congrArg (fun s => s.aux i) (h x))

public theorem overlap (v w : (A.tags π c).Framed) :
    (∀ x, v.string.map (sample π c x) = w.string.map (sample π c x)) ↔
      ∃! a, v.act a = w := by
  constructor
  · intro h
    exact existsUnique_of_exists_of_unique
      (Tags.Framed.exists_act Frame.algebraMap_injective (ext_sample _ _ h))
      (fun _ _ e e' => Tags.Framed.act_injective _ Frame.algebraMap_injective (e.trans e'.symm))
  · rintro ⟨_,rfl,_⟩ x
    rw [Tags.Framed.string_act]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
